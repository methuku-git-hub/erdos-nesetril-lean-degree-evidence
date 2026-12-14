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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09792
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3841857) 67108864, #[(⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111594, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08334, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19133, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20057, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20856, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25852, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove9), (EN.Certificate.SharedKeys.v26303, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30449, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30449, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36816, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28450, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove116), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove105), (EN.Certificate.SharedKeys.v37245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1380099) 67108864, #[(⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6829, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08335, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18118, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove92), (EN.Certificate.SharedKeys.v19097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove83), (EN.Certificate.SharedKeys.v20057, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20856, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v24674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove93), (EN.Certificate.SharedKeys.v26060, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove85), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove94), (EN.Certificate.SharedKeys.v26201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove87), (EN.Certificate.SharedKeys.v30449, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove95), (EN.Certificate.SharedKeys.v30363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove90), (EN.Certificate.SharedKeys.v36816, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove121), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v29744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v34926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37036, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3841857) 67108864, #[(⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43900, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08334, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v18439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove1), (EN.Certificate.SharedKeys.v19133, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove2), (EN.Certificate.SharedKeys.v20057, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove3), (EN.Certificate.SharedKeys.v20856, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove4), (EN.Certificate.SharedKeys.v25768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove5), (EN.Certificate.SharedKeys.v26201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove6), (EN.Certificate.SharedKeys.v28180, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove7), (EN.Certificate.SharedKeys.v30363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove8), (EN.Certificate.SharedKeys.v25852, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove9), (EN.Certificate.SharedKeys.v26303, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove10), (EN.Certificate.SharedKeys.v30449, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove11), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove12), (EN.Certificate.SharedKeys.v30449, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove13), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove14), (EN.Certificate.SharedKeys.v36816, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove15), (EN.Certificate.SharedKeys.v36862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove16), (EN.Certificate.SharedKeys.v28450, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v37051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove116), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v37220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove105), (EN.Certificate.SharedKeys.v37245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v37315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08332 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1021663) 33554432, #[(⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43888, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111981, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111988, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111989, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08333, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove0), (EN.Certificate.SharedKeys.v25981, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove33), (EN.Certificate.SharedKeys.v32075, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove34), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove121), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove36), (EN.Certificate.SharedKeys.v28450, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove17), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove18), (EN.Certificate.SharedKeys.v29744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove19), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove20), (EN.Certificate.SharedKeys.v27631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove111), (EN.Certificate.SharedKeys.v32250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove38), (EN.Certificate.SharedKeys.v34926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove39), (EN.Certificate.SharedKeys.v37036, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove40), (EN.Certificate.SharedKeys.v37051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove116), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove115), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove23), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove24), (EN.Certificate.SharedKeys.v28450, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove41), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove42), (EN.Certificate.SharedKeys.v37051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove96), (EN.Certificate.SharedKeys.v37089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove91), (EN.Certificate.SharedKeys.v37220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove105), (EN.Certificate.SharedKeys.v37245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove104), (EN.Certificate.SharedKeys.v37315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove27), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove28), (EN.Certificate.SharedKeys.v29744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove45), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove46), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove47), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove48), (EN.Certificate.SharedKeys.v37315, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove29), (EN.Certificate.SharedKeys.v37393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove30), (EN.Certificate.SharedKeys.v37439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove31), (EN.Certificate.SharedKeys.v37494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1230941) 67108864, #[(⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03098, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08343, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10416, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10626, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11484, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v11001, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13830, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13969, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11121, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14687, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14726, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11792, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-701091) 33554432, #[(⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10416, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11484, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10477, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13830, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12877, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14687, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14827, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-358575) 16777216, #[(⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03102, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06770, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove147), (EN.Certificate.SharedKeys.v08070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10626, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11484, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13969, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v13007, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14726, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v15490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-895855) 67108864, #[(⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08441, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (EN.Certificate.SharedKeys.v10477, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v11001, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13830, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13969, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11247, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14827, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v11792, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03095 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-983565) 67108864, #[(⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (EN.Certificate.SharedKeys.v12877, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v13007, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14494, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v11121, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14687, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14726, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11247, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14827, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v11792, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (7129) 262144, #[(⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08343, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17698, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19143, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26216, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26237, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30366, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19266, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26316, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26327, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20898, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30679, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32524, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32746, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33831, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35024, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37517, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35066, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37328, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37576, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37795, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (411009) 16777216, #[(⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08342, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18467, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19143, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20362, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25783, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26216, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30366, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26316, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30456, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30530, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29904, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33831, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37091, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37495, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37517, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37328, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37576, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37614, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37730, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37795, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (412983) 33554432, #[(⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08341, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (EN.Certificate.SharedKeys.v19153, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20362, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26237, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30366, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25875, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26327, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30456, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30540, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30679, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28688, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32746, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29904, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33831, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37495, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37517, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37261, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37576, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37624, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37730, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37795, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2575) 8388608, #[(⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08340, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18846, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25783, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26216, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26237, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30366, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20830, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20898, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30530, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30540, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30679, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34916, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35024, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37091, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37495, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37517, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35699, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37614, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37624, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37730, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37795, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (277185) 67108864, #[(⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19266, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26316, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25875, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26327, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30456, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20830, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20898, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30530, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30540, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30679, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34940, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35066, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37328, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37261, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37576, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35699, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37614, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37624, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37730, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37795, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08337 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-134425) 8388608, #[(⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08338, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28074, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32524, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28688, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32746, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29904, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33831, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34916, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35024, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37091, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37150, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37495, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37517, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34940, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35066, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37328, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37261, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37576, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35699, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37614, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37624, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37730, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37795, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-447705) 16777216, #[(⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08349, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10444, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10444, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11503, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v11007, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14348, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11127, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14694, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v14694, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2447393) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove220), (EN.Certificate.SharedKeys.v06686, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10444, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11503, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11548, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14348, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12911, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14510, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14694, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v15156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14845, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2447393) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-331181) 67108864, #[(⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03155, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08455, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (EN.Certificate.SharedKeys.v10519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11548, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v11007, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13857, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14348, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11253, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14845, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14845, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v11798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03153 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-256665) 16777216, #[(⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1788, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03154, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (EN.Certificate.SharedKeys.v12911, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v12911, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14510, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v11127, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14694, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v14694, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11253, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14845, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14845, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v11798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (64355) 16777216, #[(⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112119, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08349, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17699, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19144, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19144, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20858, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19233, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26218, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26218, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30367, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19267, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26317, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26317, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30586, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20899, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32527, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32712, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32712, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33835, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35025, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37518, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35067, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37329, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37329, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37577, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-193955) 33554432, #[(⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08348, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove221), (EN.Certificate.SharedKeys.v18471, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19144, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20365, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20858, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25785, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26218, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28923, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30367, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25866, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26317, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30457, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30586, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28658, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32712, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29908, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33835, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37092, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37496, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37518, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37251, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37329, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37546, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37577, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37615, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37731, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-193955) 33554432, #[(⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-142597) 67108864, #[(⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08347, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18847, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19233, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25785, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26218, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25785, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26218, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28923, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30367, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20831, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20899, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34917, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35025, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37092, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37092, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37496, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37518, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35700, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37615, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37615, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37731, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1205403) 67108864, #[(⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112118, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08346, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18866, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19267, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25866, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26317, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25866, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26317, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30457, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30586, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20831, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20899, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35067, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37251, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37329, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37251, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37329, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37546, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37577, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35700, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37615, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37615, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37731, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08344 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1070209) 67108864, #[(⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112118, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28077, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32527, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28658, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32712, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28658, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32712, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29908, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33835, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34917, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35025, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37092, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37092, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37140, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37496, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37518, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34941, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35067, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37251, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37329, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37251, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37329, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37546, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37577, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35700, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37615, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37615, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37731, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-244497) 16777216, #[(⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03206, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10451, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10633, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10982, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13878, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13989, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14365, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14701, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v14733, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11781, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1014035) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03215, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06707, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08104, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10451, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10505, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11566, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13878, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14365, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12925, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14523, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14701, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1083881) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03210, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06790, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove147), (EN.Certificate.SharedKeys.v08104, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10633, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11566, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13989, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14365, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v13020, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14523, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14733, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14821, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v15439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5485) 2097152, #[(⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03205, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08407, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (EN.Certificate.SharedKeys.v10505, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11566, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v10982, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13878, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13989, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14365, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11112, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v14821, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v11781, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03203 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-626375) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1788, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03204, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (EN.Certificate.SharedKeys.v12925, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v13020, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14523, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v11088, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14701, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v14733, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11112, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v14821, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v11781, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15439, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2207377) 67108864, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17700, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19145, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19154, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19226, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26217, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26228, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30368, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19260, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26318, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26328, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20894, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32717, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32751, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33841, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35006, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35048, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37340, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37578, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35777, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1708443) 67108864, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08355, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18472, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19145, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20368, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25784, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26217, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30368, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25867, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26318, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30458, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30520, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32717, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29913, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33841, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37093, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37252, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37547, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37578, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37603, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37732, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1306471) 67108864, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08354, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (EN.Certificate.SharedKeys.v19154, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20368, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25794, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26228, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30368, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25876, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26328, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30458, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30521, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32751, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29913, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33841, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37098, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37262, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37340, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37547, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37578, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37604, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37732, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-824121) 67108864, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18843, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19226, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25784, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26217, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25794, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26228, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30368, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20824, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20894, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30520, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30521, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34907, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35006, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37093, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37098, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35686, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35777, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37603, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37604, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37732, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-646233) 33554432, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08352, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19260, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25867, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26318, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25876, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26328, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30458, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20824, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20894, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30520, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30521, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35048, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37252, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37262, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37340, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37547, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37578, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35686, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35777, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37603, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37604, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37732, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08350 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-255867) 33554432, #[(⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08351, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28082, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32531, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32717, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32751, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29913, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33841, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34907, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35006, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37093, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37098, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35048, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37252, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37262, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37340, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37547, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37578, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35686, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35777, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37603, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37604, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37732, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (499955) 33554432, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17701, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19235, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26239, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30369, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19269, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26320, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20900, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32530, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32716, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32750, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33840, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35019, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37520, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35061, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37331, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37341, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35792, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37667, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37676, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-442361) 16777216, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08362, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18473, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20369, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30369, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25868, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26320, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30459, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30532, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32716, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29912, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33840, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37094, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37520, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37253, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37331, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37548, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37616, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37667, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37733, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (85457) 33554432, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08361, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18499, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (EN.Certificate.SharedKeys.v19156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20369, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20860, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26239, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30369, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25877, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30459, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30541, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28691, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32750, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29912, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33840, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37099, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37520, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37263, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37341, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37548, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37625, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37676, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37733, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2731967) 67108864, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08360, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18848, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19235, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26239, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30369, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20832, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20900, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30532, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30541, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34911, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35019, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37094, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37099, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37520, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35792, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37616, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37667, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37625, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37676, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37733, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3935321) 67108864, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08359, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18867, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19269, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25868, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26320, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25877, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26330, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30459, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20832, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20900, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30532, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30541, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35061, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37253, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37331, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37263, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37341, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37548, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35792, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37616, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37667, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37625, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37676, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37733, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08357 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-43007) 1048576, #[(⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08358, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28080, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32530, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32716, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28691, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32750, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29912, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33840, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34911, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35019, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37094, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37099, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37520, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35061, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37253, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37331, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37263, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37341, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37548, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37579, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35792, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37616, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37667, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37625, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37676, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37733, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37798, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (499035) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03115, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08370, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (EN.Certificate.SharedKeys.v10423, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10647, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11491, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v11020, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13836, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13975, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14707, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14779, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v11803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15460, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15495, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (706765) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03123, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08075, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10421, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10423, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11491, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13836, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12883, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14503, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14703, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14707, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v15149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v15460, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (331507) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03119, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06776, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove147), (EN.Certificate.SharedKeys.v08075, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10645, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10647, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11491, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13975, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v13013, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14503, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14775, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14779, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v15495, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1131287) 67108864, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08367, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10421, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10645, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11490, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v11020, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13836, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13975, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14703, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14775, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15460, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15495, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03113 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-654003) 33554432, #[(⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03114, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09171, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (EN.Certificate.SharedKeys.v12883, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v13013, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14503, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v11160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14703, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14775, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14707, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14779, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v11803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15460, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15495, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-832701) 16777216, #[(⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08370, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17702, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20861, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19236, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26221, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26243, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30370, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19273, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26322, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20901, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32710, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32747, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33833, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35027, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35071, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37348, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37585, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37671, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1471213) 67108864, #[(⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08369, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20861, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25787, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26221, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30370, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26322, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30461, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32710, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29906, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33833, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37093, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37258, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37554, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37585, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37620, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37671, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37734, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-334437) 16777216, #[(⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08368, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18500, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (EN.Certificate.SharedKeys.v19160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20363, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20861, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25807, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26243, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30370, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25883, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30461, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30544, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28689, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32747, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29906, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33833, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37105, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37270, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37348, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37554, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37585, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37629, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37734, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1902667) 16777216, #[(⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08367, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18849, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19236, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25787, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26221, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25807, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26243, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30370, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20833, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20901, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30544, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34918, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35027, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37093, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37105, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35702, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37620, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37671, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37629, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37734, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2844943) 67108864, #[(⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08366, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19273, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26322, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25883, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30461, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20833, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20901, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30544, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34945, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35071, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37258, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37270, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37348, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37554, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37585, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35702, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37620, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37671, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37629, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37734, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08364 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (55033) 33554432, #[(⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08365, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28075, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28655, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32710, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28689, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32747, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29906, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33833, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34918, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35027, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37093, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37146, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37105, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34945, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35071, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37258, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37336, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37270, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37348, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37554, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37585, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35702, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37620, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37671, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37629, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37734, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-753249) 33554432, #[(⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08377, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10430, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v11039, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13982, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14342, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14765, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11814, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15505, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15648, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-846533) 33554432, #[(⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03144, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08082, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10430, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10484, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11541, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14342, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14499, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove227), (EN.Certificate.SharedKeys.v14693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v15142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14735, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15648, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1443735) 67108864, #[(⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03139, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06783, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove147), (EN.Certificate.SharedKeys.v08082, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10654, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11497, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10715, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11541, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13982, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14342, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12975, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14499, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove227), (EN.Certificate.SharedKeys.v14765, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v15505, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15648, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3815845) 67108864, #[(⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03134, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08448, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (EN.Certificate.SharedKeys.v10484, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10715, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11541, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v11039, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13982, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14342, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14735, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v11814, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15505, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15648, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03132 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-364301) 67108864, #[(⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1788, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03133, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09116, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (EN.Certificate.SharedKeys.v12839, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v12975, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14499, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove227), (EN.Certificate.SharedKeys.v11141, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14765, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15142, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11220, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14735, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v11814, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15505, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15648, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2999661) 67108864, #[(⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08377, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17703, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19239, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26222, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30371, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19270, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26321, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26334, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30591, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20903, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30684, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32711, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32748, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33834, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35029, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35069, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37335, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37347, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37584, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37800, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-141383) 67108864, #[(⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08376, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18469, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20364, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25788, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26222, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28922, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30371, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26321, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30460, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30591, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30536, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28657, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32711, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29907, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33834, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37094, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37257, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37335, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37553, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37584, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37735, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37800, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2123463) 67108864, #[(⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08375, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18501, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (EN.Certificate.SharedKeys.v19161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20364, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25809, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28922, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30371, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25881, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26334, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30460, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30591, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30547, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30684, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32748, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29907, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33834, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37106, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37269, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37347, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37553, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37584, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37735, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37800, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-68403) 524288, #[(⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08374, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18852, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19239, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25788, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26222, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25809, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26245, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28922, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30371, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20836, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20903, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30536, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30547, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30684, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35029, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37094, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37106, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35705, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37735, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37800, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (107433) 67108864, #[(⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08373, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18868, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19270, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26321, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25881, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26334, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30460, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30591, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20836, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20903, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30536, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30547, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30684, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34943, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35069, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37257, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37335, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37269, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37347, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37553, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37584, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35705, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37735, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37800, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09904
end
