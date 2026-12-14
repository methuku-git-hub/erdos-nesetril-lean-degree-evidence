module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10368
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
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
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1707403) 67108864, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02955, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05749, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v07957, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v07958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10833, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10072, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v11315, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13247, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14178, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10075, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v13249, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11317, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14970, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-22887) 1048576, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02950, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06623, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v07958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10255, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10833, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12679, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13247, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14178, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10639, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11317, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14737, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v14970, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1132625) 67108864, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02951, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove215), (EN.Certificate.SharedKeys.v06622, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v07957, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10255, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10833, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10636, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11315, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14178, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12681, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13249, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14735, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-238791) 33554432, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02948, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove215), (EN.Certificate.SharedKeys.v08693, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (EN.Certificate.SharedKeys.v10072, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v10636, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11315, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v12679, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13247, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14178, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v13483, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14735, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14737, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v14970, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (141511) 16777216, #[(⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08697, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17791, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19556, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19614, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26848, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22959, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v27060, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31023, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30536, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32093, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32279, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32682, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33242, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v38194, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v38768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38304, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38846, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38927, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39092, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39236, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39405, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39574, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-214489) 33554432, #[(⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08696, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19556, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20074, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24813, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28204, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26545, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v30895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31023, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37878, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27648, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32279, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33242, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38194, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38803, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38846, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v39001, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39092, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39314, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39405, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-361099) 33554432, #[(⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08695, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18546, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19614, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20074, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26436, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26848, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28204, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26725, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27060, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31023, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37878, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28514, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32682, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33242, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37063, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38884, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38927, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39001, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39092, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39483, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39574, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (311019) 67108864, #[(⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08694, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21891, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24813, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26436, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26848, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28204, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30536, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37878, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32260, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38194, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37063, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v39158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39236, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39314, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39405, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39483, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39574, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (343719) 67108864, #[(⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08693, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22525, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22959, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26545, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v26725, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27060, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31023, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30536, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37878, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38262, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove216), (EN.Certificate.SharedKeys.v38304, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38803, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38846, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38884, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38927, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39001, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39092, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39236, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39314, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39405, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39483, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39574, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08691 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (405409) 33554432, #[(⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08692, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26528, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32093, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27648, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32279, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28514, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32682, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33242, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32260, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38194, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37063, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38262, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove216), (EN.Certificate.SharedKeys.v38304, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38803, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38846, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38884, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38927, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39001, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39092, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39236, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39314, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39405, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39483, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39574, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-941385) 33554432, #[(⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02963, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08704, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (EN.Certificate.SharedKeys.v10103, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v10499, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11324, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v12687, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13256, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13690, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14185, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v13518, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14632, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove218), (EN.Certificate.SharedKeys.v14748, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14984, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14834, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15221, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15383, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1612871) 33554432, #[(⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02975, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05762, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v07964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v07996, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10103, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v11324, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13256, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14185, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10166, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v13295, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11402, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14216, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14632, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove218), (EN.Certificate.SharedKeys.v14984, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15383, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-118565) 33554432, #[(⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02970, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06490, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v07964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10243, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove219), (EN.Certificate.SharedKeys.v10839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10499, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11324, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13690, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14185, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12698, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (EN.Certificate.SharedKeys.v13295, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13695, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove221), (EN.Certificate.SharedKeys.v14216, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14748, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14984, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15221, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15383, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-37027) 8388608, #[(⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02966, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06496, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v07996, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10243, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove219), (EN.Certificate.SharedKeys.v10839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12687, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13256, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13690, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14185, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10510, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11402, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13695, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove221), (EN.Certificate.SharedKeys.v14216, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14834, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15221, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15383, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02961 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4860259) 67108864, #[(⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02962, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10166, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v12698, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (EN.Certificate.SharedKeys.v13295, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10510, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11402, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13695, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove221), (EN.Certificate.SharedKeys.v14216, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13518, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14632, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove218), (EN.Certificate.SharedKeys.v14748, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14984, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14834, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15221, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15383, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1163109) 67108864, #[(⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08704, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17792, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19558, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19610, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20959, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26844, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27020, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v27059, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30534, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36823, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36869, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37935, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32094, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32280, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33244, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v38195, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38733, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v38770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38307, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38849, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38926, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39093, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39237, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39406, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39575, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1962929) 33554432, #[(⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08703, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19558, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20075, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20959, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24816, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28205, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26551, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27020, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v30898, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36823, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37880, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37935, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27649, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32280, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33244, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38195, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38806, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38849, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v39002, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39093, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39315, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39406, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39666, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-413639) 33554432, #[(⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08702, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18524, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19610, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20075, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20959, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26432, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26844, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28205, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27059, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30898, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36784, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36869, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37880, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37935, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28491, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33244, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37065, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38733, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38926, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39002, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39093, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39484, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39575, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39666, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-757905) 8388608, #[(⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08701, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24816, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26432, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26844, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28205, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30534, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36823, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36784, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36869, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37880, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37935, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32227, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38195, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37065, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38733, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v39159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39237, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39315, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39406, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39484, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39575, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39666, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3426177) 67108864, #[(⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08700, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26551, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27020, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v26723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27059, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30898, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30534, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36823, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36784, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36869, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37880, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37935, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38265, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38307, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38806, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38849, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38926, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39002, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39093, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39237, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39315, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39406, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39484, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39575, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39666, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08698 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1590249) 16777216, #[(⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08699, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26529, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32094, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27649, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32280, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28491, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33244, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32227, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38195, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37065, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38733, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38265, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38307, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38806, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38849, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38926, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39002, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39093, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39237, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39315, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39406, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39484, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39575, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39666, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4251443) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1781, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02984, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08711, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (EN.Certificate.SharedKeys.v10110, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v10590, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11330, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v12692, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13263, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13743, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v13490, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14625, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14755, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14991, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14852, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15041, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15390, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3278301) 33554432, #[(⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02996, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05769, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v07971, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v08017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10853, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10110, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v11330, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13263, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v13307, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11415, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14625, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14991, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15041, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15390, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-990745) 33554432, #[(⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02991, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v07971, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10266, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10853, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10590, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11330, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13743, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12634, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (EN.Certificate.SharedKeys.v13307, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13789, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14755, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14991, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15390, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2667323) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02987, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06643, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v08017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10266, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10853, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12692, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13263, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13743, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10692, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11415, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13789, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14852, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15041, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15390, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02982 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-868285) 33554432, #[(⟨5, 223, 2, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02983, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08742, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10152, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v12634, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (EN.Certificate.SharedKeys.v13307, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10692, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11415, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13789, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13490, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14625, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14755, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14991, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14852, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15041, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15390, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2358549) 67108864, #[(⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08711, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17793, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19559, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19611, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20960, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26846, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30783, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22960, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v27057, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30537, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36824, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37936, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32095, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32281, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32673, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33245, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v38196, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38734, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v38771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38306, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38848, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38925, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39094, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39238, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39407, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39576, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (703843) 67108864, #[(⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08710, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19559, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20076, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20960, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24819, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28207, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30783, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26549, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v30897, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36824, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37936, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27650, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32281, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33245, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35031, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38196, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38805, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38848, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v39003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39094, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39316, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39407, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39667, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-187885) 8388608, #[(⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08709, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18531, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19611, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20076, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20960, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26434, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26846, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28207, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30783, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26721, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27057, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30897, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36785, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37936, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28506, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32673, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33245, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37066, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38734, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38925, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39094, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39485, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39576, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39667, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-70571) 8388608, #[(⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08708, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21892, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24819, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26434, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26846, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28207, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30783, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28177, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30537, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36824, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36785, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37936, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32263, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35031, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38196, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37066, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38734, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v39160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39238, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39316, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39407, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39485, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39576, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39667, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-101015) 33554432, #[(⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08707, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22526, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22960, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26549, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v26721, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27057, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30897, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28177, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30537, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36824, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36785, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36870, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37936, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38264, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38306, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38805, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38848, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38925, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39094, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39238, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39316, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39407, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39485, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39576, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39667, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08705 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1128329) 67108864, #[(⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08706, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32095, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27650, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32281, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28506, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32673, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33245, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32263, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35031, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38196, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37066, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38734, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38771, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38264, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38306, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38805, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38848, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38925, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39094, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39238, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39316, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39407, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39485, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39576, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39667, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows10448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-100795) 8388608, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03057, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08718, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v12591, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (EN.Certificate.SharedKeys.v13366, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10709, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11472, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13805, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove221), (EN.Certificate.SharedKeys.v14316, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13525, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove214), (EN.Certificate.SharedKeys.v14636, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove222), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14873, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove206), (EN.Certificate.SharedKeys.v15123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15251, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-507543) 33554432, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03071, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05811, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v08043, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v08063, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10918, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10205, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (EN.Certificate.SharedKeys.v11456, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13345, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14283, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v13366, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11472, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14316, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14636, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1464495) 67108864, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03062, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06651, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v08063, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10249, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove219), (EN.Certificate.SharedKeys.v10918, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12736, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13345, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14283, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10709, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11472, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13805, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove221), (EN.Certificate.SharedKeys.v14316, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14873, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove206), (EN.Certificate.SharedKeys.v15123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15251, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-21683) 2097152, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03066, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06510, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v08043, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10249, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove219), (EN.Certificate.SharedKeys.v10918, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10580, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11456, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14283, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12591, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (EN.Certificate.SharedKeys.v13366, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13805, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove221), (EN.Certificate.SharedKeys.v14316, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove222), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15251, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03056 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-264511) 16777216, #[(⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03059, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08903, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (EN.Certificate.SharedKeys.v10205, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (EN.Certificate.SharedKeys.v10580, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11456, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v12736, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13345, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14283, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v13525, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove214), (EN.Certificate.SharedKeys.v14636, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove222), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14873, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove206), (EN.Certificate.SharedKeys.v15123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15251, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-281219) 16777216, #[(⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08718, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17794, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19560, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19615, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20961, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22754, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26784, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26850, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30785, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22965, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27021, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v27073, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31040, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30519, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32125, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32328, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32705, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33302, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v38308, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38850, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39095, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39239, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39408, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39577, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-743849) 33554432, #[(⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08717, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18190, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19560, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20100, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20961, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24841, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26784, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28250, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30785, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26552, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27021, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v30900, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31040, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34892, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27689, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32328, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29817, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33302, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35036, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37202, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v38807, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38850, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v39004, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39095, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39317, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39408, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39668, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-322185) 33554432, #[(⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08716, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18547, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19615, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20100, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20961, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26428, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (EN.Certificate.SharedKeys.v26850, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28250, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30785, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26728, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27073, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30900, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31040, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (EN.Certificate.SharedKeys.v36875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32705, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29817, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33302, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37202, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v38886, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39004, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39095, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39486, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39577, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39668, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-155) 16384, #[(⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08715, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21858, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22754, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24841, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26784, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26428, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (EN.Certificate.SharedKeys.v26850, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28250, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30785, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28135, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30519, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34892, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (EN.Certificate.SharedKeys.v36875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32229, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v35036, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37202, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v39161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39239, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39317, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39408, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39486, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39577, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39668, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-354727) 33554432, #[(⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08714, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22531, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22965, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26552, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27021, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v26728, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27073, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30900, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31040, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28135, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30519, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34892, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (EN.Certificate.SharedKeys.v36875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38266, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38308, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38807, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38850, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38886, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39004, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39095, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39239, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39317, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39408, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39486, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39577, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39668, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08712 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1187827) 33554432, #[(⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08713, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26541, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32125, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27689, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32328, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32705, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29817, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33302, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32229, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v35036, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37085, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37202, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v38266, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38308, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38807, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38850, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38886, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39004, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39095, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39239, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39317, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39408, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39486, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39577, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39668, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-730843) 67108864, #[(⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08725, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17795, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19562, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19617, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20963, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22757, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26786, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26852, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22967, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27023, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v27074, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31041, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30522, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32326, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32703, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33300, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v38309, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38851, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38930, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39096, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39240, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39409, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39578, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1295421) 16777216, #[(⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08724, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19562, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20101, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20963, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24844, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26786, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28251, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26553, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27023, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v30901, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31041, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27686, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32326, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33300, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35038, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37203, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v38808, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38851, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v39005, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39096, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39318, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39409, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39669, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-802705) 16777216, #[(⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18548, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19617, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20101, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20963, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26430, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (EN.Certificate.SharedKeys.v26852, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28251, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26729, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27074, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30901, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31041, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (EN.Certificate.SharedKeys.v36876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28529, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32703, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33300, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37203, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v38887, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38930, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39005, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39096, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39487, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39578, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39669, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1527997) 33554432, #[(⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08722, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21863, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22757, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24844, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26786, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26430, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (EN.Certificate.SharedKeys.v26852, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28251, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28143, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30522, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (EN.Certificate.SharedKeys.v36876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32231, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v35038, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37203, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v39162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39240, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39318, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39409, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39487, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39578, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39669, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-92357) 2097152, #[(⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08721, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22967, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26553, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27023, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v26729, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27074, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30901, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31041, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28143, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30522, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (EN.Certificate.SharedKeys.v36876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38267, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38309, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38808, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38851, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38887, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38930, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39005, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39096, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39240, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39318, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39409, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39487, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39578, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39669, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08719 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1973077) 33554432, #[(⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08720, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26505, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27686, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32326, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28529, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32703, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33300, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32231, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v35038, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37086, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37203, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove223), (EN.Certificate.SharedKeys.v38267, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38309, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38808, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38851, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38887, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38930, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39005, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39096, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39162, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39240, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39318, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39409, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39487, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39578, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39669, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-418997) 33554432, #[(⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02908, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08732, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (EN.Certificate.SharedKeys.v10102, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (EN.Certificate.SharedKeys.v10464, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11298, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v12630, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13652, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v13551, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14631, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14717, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove222), (EN.Certificate.SharedKeys.v14951, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14802, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15354, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-127839) 8388608, #[(⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02920, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05736, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v07907, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v07938, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10789, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10102, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (EN.Certificate.SharedKeys.v11298, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10132, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove227), (EN.Certificate.SharedKeys.v13215, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11375, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14631, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14951, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15354, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (68935) 33554432, #[(⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02915, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06455, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v07907, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10243, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove228), (EN.Certificate.SharedKeys.v10789, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10464, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11298, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13652, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13215, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13695, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14717, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove222), (EN.Certificate.SharedKeys.v14951, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15354, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3180353) 67108864, #[(⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02911, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06524, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v07938, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10243, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove228), (EN.Certificate.SharedKeys.v10789, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12630, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13652, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10594, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11375, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13695, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14802, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15354, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02906 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1374791) 67108864, #[(⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02907, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08861, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10132, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove227), (EN.Certificate.SharedKeys.v12665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13215, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10594, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11375, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13695, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13551, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14631, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14717, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove222), (EN.Certificate.SharedKeys.v14951, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14802, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15192, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15354, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2272531) 67108864, #[(⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08732, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17796, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19563, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19618, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22761, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26853, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30788, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22971, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27025, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v27075, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31042, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30529, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36831, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37940, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32089, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32274, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32651, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33237, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v38189, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38727, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove229), (EN.Certificate.SharedKeys.v38758, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38854, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38933, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39241, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39410, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39579, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-842413) 33554432, #[(⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18168, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19563, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20070, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24823, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30788, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26555, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27025, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v30902, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31042, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34886, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36831, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37884, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37940, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27644, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32274, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29763, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33237, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35015, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38189, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38758, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38811, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38854, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v39006, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39319, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39410, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39670, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1421173) 67108864, #[(⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18517, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19618, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20070, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26432, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (EN.Certificate.SharedKeys.v26853, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30788, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27075, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30902, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31042, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36784, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (EN.Certificate.SharedKeys.v36877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37884, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37940, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28487, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32651, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29763, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33237, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37059, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (EN.Certificate.SharedKeys.v38727, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove229), (EN.Certificate.SharedKeys.v37137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38758, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38890, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38933, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39006, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39488, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39579, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39670, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5629) 524288, #[(⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08729, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21864, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22761, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24823, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26432, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove224), (EN.Certificate.SharedKeys.v26853, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30788, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30529, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34886, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36831, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36784, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (EN.Certificate.SharedKeys.v36877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37884, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37940, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32233, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35015, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38189, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37059, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (EN.Certificate.SharedKeys.v38727, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove229), (EN.Certificate.SharedKeys.v37137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38758, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v39163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39241, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39319, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39410, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39488, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39579, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39670, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-339163) 67108864, #[(⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08728, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22535, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22971, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26555, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27025, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v26731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27075, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30902, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31042, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30529, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34886, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36831, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36784, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove225), (EN.Certificate.SharedKeys.v36877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37884, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37940, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38270, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38811, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38854, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38890, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38933, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39006, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39241, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39319, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39410, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39488, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39579, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39670, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08726 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-495689) 67108864, #[(⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08727, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26520, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32089, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27644, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32274, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28487, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32651, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29763, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33237, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32233, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35015, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38189, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37059, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove226), (EN.Certificate.SharedKeys.v38727, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove229), (EN.Certificate.SharedKeys.v37137, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38758, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38270, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38811, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38854, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38890, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38933, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39006, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39163, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39241, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39319, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39410, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39488, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39579, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39670, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (42089) 33554432, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02884, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08739, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v12598, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (EN.Certificate.SharedKeys.v13223, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10674, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11385, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13710, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13558, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove214), (EN.Certificate.SharedKeys.v14617, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14697, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove222), (EN.Certificate.SharedKeys.v14928, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14822, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15011, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (80197) 67108864, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02898, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05728, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v07900, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v07945, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10092, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (EN.Certificate.SharedKeys.v11289, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14084, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v13223, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11385, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14617, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14928, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15011, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-106323) 16777216, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02889, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06609, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v07945, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10234, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove228), (EN.Certificate.SharedKeys.v10774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12622, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13171, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13643, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14084, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10674, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11385, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13710, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14822, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15011, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02883 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-9905) 524288, #[(⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02893, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06419, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v07900, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10234, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove228), (EN.Certificate.SharedKeys.v10774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10433, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11289, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13643, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove217), (EN.Certificate.SharedKeys.v14084, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12598, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove220), (EN.Certificate.SharedKeys.v13223, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13710, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14697, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove222), (EN.Certificate.SharedKeys.v14928, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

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

end EN.Certificate.ReplayDegreeRows.Rows10480
end
