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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08064
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P021
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P047
public import ENReplay.Keys.P050
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-216689) 16777216, #[(⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06995, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v22017, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (EN.Certificate.SharedKeys.v22472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24396, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v26276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27181, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27181, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30699, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31235, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v32463, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32521, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33013, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33082, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33737, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33828, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33737, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33828, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34518, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34590, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34632, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34682, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-197029) 67108864, #[(⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06994, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v25119, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (EN.Certificate.SharedKeys.v25304, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25473, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28765, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28909, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29481, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29650, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28765, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28909, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29481, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29650, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31581, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31979, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32028, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32463, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32521, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33013, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33082, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33737, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33828, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33737, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33828, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34518, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34590, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34632, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34682, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-426939) 16777216, #[(⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03502, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v07004, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove49), (EN.Certificate.SharedKeys.v08221, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10916, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove97), (EN.Certificate.SharedKeys.v11748, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10916, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove98), (EN.Certificate.SharedKeys.v11748, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14293, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13343, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove42), (EN.Certificate.SharedKeys.v15094, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15393, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15094, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15393, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15693, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15792, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-884907) 67108864, #[(⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03506, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06939, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v08221, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10848, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v11748, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10848, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v11748, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14232, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13186, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v14591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove42), (EN.Certificate.SharedKeys.v14992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15393, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v14992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15393, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15630, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15792, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-638241) 33554432, #[(⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03501, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove57), (EN.Certificate.SharedKeys.v08999, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove58), (EN.Certificate.SharedKeys.v10848, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v10916, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove97), (EN.Certificate.SharedKeys.v11748, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v13413, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove111), (EN.Certificate.SharedKeys.v14232, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14293, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15094, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15393, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15442, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15630, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15693, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15792, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-638241) 33554432, #[(⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-999353) 67108864, #[(⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 7, 11, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03500, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v12059, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove62), (EN.Certificate.SharedKeys.v13186, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v13343, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove42), (EN.Certificate.SharedKeys.v13910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15094, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15393, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v13910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v14992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15094, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15393, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15442, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15630, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15693, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15792, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-573491) 67108864, #[(⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07004, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v16671, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove64), (EN.Certificate.SharedKeys.v17450, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v18826, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (EN.Certificate.SharedKeys.v19892, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v18826, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove68), (EN.Certificate.SharedKeys.v19892, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23163, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v22475, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24452, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v26422, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26422, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30746, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31290, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25306, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25582, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28912, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28912, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31625, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v32030, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32522, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33083, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34683, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (447649) 67108864, #[(⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07003, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v17272, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove108), (EN.Certificate.SharedKeys.v17450, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v19721, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19892, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v19721, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19892, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23415, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v24400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24452, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v27184, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v27184, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v31238, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31290, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25476, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25582, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v29484, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v29484, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31982, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32030, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33014, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33083, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34633, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34683, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (71815) 67108864, #[(⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07002, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove90), (EN.Certificate.SharedKeys.v18605, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (EN.Certificate.SharedKeys.v18826, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (EN.Certificate.SharedKeys.v19721, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19892, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v22879, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23163, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23415, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26422, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27184, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v30702, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30746, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31238, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31290, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28768, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28912, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29484, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v31584, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31625, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31982, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32030, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33738, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34519, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34633, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34683, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (71815) 67108864, #[(⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (89745) 33554432, #[(⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07001, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v22020, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (EN.Certificate.SharedKeys.v22475, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24452, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v26273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26422, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27184, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26422, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27184, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30702, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30746, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31238, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31290, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v32464, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32522, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33014, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33083, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33738, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33738, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34519, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34633, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34683, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-393763) 33554432, #[(⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07000, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v25121, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (EN.Certificate.SharedKeys.v25306, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25476, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25582, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28768, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28912, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29484, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28768, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28912, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29484, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31584, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31625, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31982, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32030, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32464, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32522, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33014, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33083, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33738, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33738, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34519, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34633, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34683, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-434351) 67108864, #[(⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03518, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v07010, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove49), (EN.Certificate.SharedKeys.v08226, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10897, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove97), (EN.Certificate.SharedKeys.v11755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10897, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove98), (EN.Certificate.SharedKeys.v11755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14306, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14485, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v15108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove100), (EN.Certificate.SharedKeys.v15417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove101), (EN.Certificate.SharedKeys.v15417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15797, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-305527) 16777216, #[(⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03519, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v07009, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v08226, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v11755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v11755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14485, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13386, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v14596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v15106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15797, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-223881) 67108864, #[(⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03517, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove57), (EN.Certificate.SharedKeys.v08974, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove58), (EN.Certificate.SharedKeys.v10895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v10897, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove97), (EN.Certificate.SharedKeys.v11755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v13392, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove111), (EN.Certificate.SharedKeys.v14305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14306, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14485, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13898, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v15106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove100), (EN.Certificate.SharedKeys.v15417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15797, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-223881) 67108864, #[(⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03517, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove57), (EN.Certificate.SharedKeys.v08974, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove58), (EN.Certificate.SharedKeys.v10895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v10897, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove97), (EN.Certificate.SharedKeys.v11755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v13392, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove111), (EN.Certificate.SharedKeys.v14305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14306, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14485, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13898, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v15106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove100), (EN.Certificate.SharedKeys.v15417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15797, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-980429) 67108864, #[(⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03516, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v12135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove62), (EN.Certificate.SharedKeys.v13386, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v13388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v13898, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v15106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove100), (EN.Certificate.SharedKeys.v15417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v13898, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v15106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove101), (EN.Certificate.SharedKeys.v15417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15797, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-982201) 67108864, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07010, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v16672, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove64), (EN.Certificate.SharedKeys.v17451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v18823, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (EN.Certificate.SharedKeys.v19893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v18823, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove68), (EN.Certificate.SharedKeys.v19893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23165, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23480, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v22482, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24453, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (EN.Certificate.SharedKeys.v27288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove76), (EN.Certificate.SharedKeys.v27288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30747, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31291, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25309, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25585, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28918, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29659, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28918, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29659, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31626, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v32031, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32523, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33084, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33830, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33830, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34592, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34684, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-121) 4096, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07009, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v17276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove82), (EN.Certificate.SharedKeys.v17451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v19723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v19723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23480, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v24411, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24453, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v27193, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v27193, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31291, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove3), (EN.Certificate.SharedKeys.v25585, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v29490, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29659, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v29490, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29659, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31989, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32031, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33015, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33084, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34634, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34684, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-352221) 33554432, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07008, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove90), (EN.Certificate.SharedKeys.v18602, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (EN.Certificate.SharedKeys.v18823, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (EN.Certificate.SharedKeys.v19723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v22881, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23165, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23480, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26272, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (EN.Certificate.SharedKeys.v27193, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v30709, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30747, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31291, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28774, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28918, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29490, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29659, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v31591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31626, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31989, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32031, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33739, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33830, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34520, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34592, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34634, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34684, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-352221) 33554432, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1126887) 67108864, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07007, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v22027, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (EN.Certificate.SharedKeys.v22482, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24411, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24453, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26272, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (EN.Certificate.SharedKeys.v27193, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26272, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove76), (EN.Certificate.SharedKeys.v27193, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30709, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30747, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31291, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v32465, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32523, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33015, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33084, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33739, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33830, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33739, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33830, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34520, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34592, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34634, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34684, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6911) 524288, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07006, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v25124, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (EN.Certificate.SharedKeys.v25309, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove3), (EN.Certificate.SharedKeys.v25585, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28774, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28918, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29490, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29659, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28774, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28918, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29490, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29659, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31626, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31989, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32031, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32465, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32523, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33015, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33084, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33739, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33830, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33739, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33830, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34520, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34592, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34634, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34684, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5650923) 67108864, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01384, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v04100, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove122), (EN.Certificate.SharedKeys.v04350, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove123), (EN.Certificate.SharedKeys.v05617, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove124), (EN.Certificate.SharedKeys.v06742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (EN.Certificate.SharedKeys.v05617, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove126), (EN.Certificate.SharedKeys.v06742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (EN.Certificate.SharedKeys.v08419, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (EN.Certificate.SharedKeys.v09273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v07218, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove130), (EN.Certificate.SharedKeys.v07751, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (EN.Certificate.SharedKeys.v09947, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (EN.Certificate.SharedKeys.v10580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v09947, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (EN.Certificate.SharedKeys.v10580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v11048, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (4421091) 67108864, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01380, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v04246, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove138), (EN.Certificate.SharedKeys.v04350, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove123), (EN.Certificate.SharedKeys.v06299, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove139), (EN.Certificate.SharedKeys.v06742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (EN.Certificate.SharedKeys.v06299, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove140), (EN.Certificate.SharedKeys.v06742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (EN.Certificate.SharedKeys.v09126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (EN.Certificate.SharedKeys.v09273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v07566, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove142), (EN.Certificate.SharedKeys.v07751, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (EN.Certificate.SharedKeys.v10309, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (EN.Certificate.SharedKeys.v10580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v10309, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove144), (EN.Certificate.SharedKeys.v10580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v11231, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2951517) 33554432, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01374, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v07014, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove146), (EN.Certificate.SharedKeys.v07218, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove130), (EN.Certificate.SharedKeys.v07566, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove142), (EN.Certificate.SharedKeys.v07751, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (EN.Certificate.SharedKeys.v09760, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove147), (EN.Certificate.SharedKeys.v09947, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (EN.Certificate.SharedKeys.v10309, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (EN.Certificate.SharedKeys.v10580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v09760, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove148), (EN.Certificate.SharedKeys.v09947, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (EN.Certificate.SharedKeys.v10309, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove144), (EN.Certificate.SharedKeys.v10580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v10957, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (EN.Certificate.SharedKeys.v11048, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11231, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (829135) 33554432, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01376, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove150), (EN.Certificate.SharedKeys.v05045, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove151), (EN.Certificate.SharedKeys.v05617, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove124), (EN.Certificate.SharedKeys.v06299, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove139), (EN.Certificate.SharedKeys.v06742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (EN.Certificate.SharedKeys.v07471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove152), (EN.Certificate.SharedKeys.v08419, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (EN.Certificate.SharedKeys.v09126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (EN.Certificate.SharedKeys.v09273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v09760, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove147), (EN.Certificate.SharedKeys.v09947, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (EN.Certificate.SharedKeys.v10309, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (EN.Certificate.SharedKeys.v10580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v10957, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (EN.Certificate.SharedKeys.v11048, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11231, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (829135) 33554432, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1731773) 67108864, #[(⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07016, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v16773, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove154), (EN.Certificate.SharedKeys.v17452, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (EN.Certificate.SharedKeys.v18938, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (EN.Certificate.SharedKeys.v20033, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v19895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove158), (EN.Certificate.SharedKeys.v20212, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23526, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v24488, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove162), (EN.Certificate.SharedKeys.v25055, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v25982, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v28135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (EN.Certificate.SharedKeys.v28673, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32719, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v24488, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove170), (EN.Certificate.SharedKeys.v25055, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v25982, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v28135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28673, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32719, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v28095, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v34723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v30302, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v34892, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v34910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34990, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v35032, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-14182305) 67108864, #[(⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07015, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v17025, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove186), (EN.Certificate.SharedKeys.v17452, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (EN.Certificate.SharedKeys.v18962, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (EN.Certificate.SharedKeys.v20033, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v20103, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove188), (EN.Certificate.SharedKeys.v20212, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23648, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v24696, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove190), (EN.Certificate.SharedKeys.v25055, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v26061, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v28442, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28673, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32719, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v24696, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove194), (EN.Certificate.SharedKeys.v25055, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v26061, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v28442, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28673, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32719, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v30397, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v30492, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34892, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v34948, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34990, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v35074, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1514555) 67108864, #[(⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07014, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v17653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove202), (EN.Certificate.SharedKeys.v18938, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (EN.Certificate.SharedKeys.v18962, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (EN.Certificate.SharedKeys.v20033, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v23482, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove203), (EN.Certificate.SharedKeys.v23526, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23648, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v19017, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove204), (EN.Certificate.SharedKeys.v25982, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v26061, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v32128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32719, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v19017, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove206), (EN.Certificate.SharedKeys.v25982, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v26061, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v32128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32719, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v20806, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30302, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30492, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34892, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v33116, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35032, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35074, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3633999) 67108864, #[(⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07013, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v18934, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove210), (EN.Certificate.SharedKeys.v19895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove158), (EN.Certificate.SharedKeys.v20103, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove188), (EN.Certificate.SharedKeys.v20212, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23482, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove203), (EN.Certificate.SharedKeys.v23526, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23648, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v27456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove211), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (EN.Certificate.SharedKeys.v28442, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28673, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32719, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v27456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove212), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28442, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28673, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32719, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v29675, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove213), (EN.Certificate.SharedKeys.v34910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34948, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34990, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33116, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35032, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35074, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (137181) 33554432, #[(⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07012, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove214), (EN.Certificate.SharedKeys.v18073, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove215), (EN.Certificate.SharedKeys.v24488, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove162), (EN.Certificate.SharedKeys.v24696, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove190), (EN.Certificate.SharedKeys.v25055, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v19017, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove204), (EN.Certificate.SharedKeys.v25982, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v26061, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v27456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove211), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (EN.Certificate.SharedKeys.v28442, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28673, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32719, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v20010, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove216), (EN.Certificate.SharedKeys.v28095, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v30397, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v20806, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30302, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30492, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34892, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v29675, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove213), (EN.Certificate.SharedKeys.v34910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34948, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34990, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33116, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35032, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35074, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (137181) 33554432, #[(⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-575237) 8388608, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01325, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v04081, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove122), (EN.Certificate.SharedKeys.v04331, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove123), (EN.Certificate.SharedKeys.v05512, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove124), (EN.Certificate.SharedKeys.v06676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (EN.Certificate.SharedKeys.v05554, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove126), (EN.Certificate.SharedKeys.v06717, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (EN.Certificate.SharedKeys.v08358, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (EN.Certificate.SharedKeys.v09231, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v07230, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove130), (EN.Certificate.SharedKeys.v07758, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (EN.Certificate.SharedKeys.v09870, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (EN.Certificate.SharedKeys.v10489, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v09912, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (EN.Certificate.SharedKeys.v10538, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v11009, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11435, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1965815) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01320, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v04223, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove138), (EN.Certificate.SharedKeys.v04331, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove123), (EN.Certificate.SharedKeys.v06222, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove139), (EN.Certificate.SharedKeys.v06676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (EN.Certificate.SharedKeys.v06264, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove140), (EN.Certificate.SharedKeys.v06717, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (EN.Certificate.SharedKeys.v09100, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (EN.Certificate.SharedKeys.v09231, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v07573, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove142), (EN.Certificate.SharedKeys.v07758, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (EN.Certificate.SharedKeys.v10283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (EN.Certificate.SharedKeys.v10489, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v10315, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove217), (EN.Certificate.SharedKeys.v10538, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v11210, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11435, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1058139) 33554432, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01311, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v07021, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove146), (EN.Certificate.SharedKeys.v07230, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove130), (EN.Certificate.SharedKeys.v07573, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove142), (EN.Certificate.SharedKeys.v07758, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (EN.Certificate.SharedKeys.v09749, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove147), (EN.Certificate.SharedKeys.v09870, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (EN.Certificate.SharedKeys.v10283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (EN.Certificate.SharedKeys.v10489, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v09766, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove218), (EN.Certificate.SharedKeys.v09912, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (EN.Certificate.SharedKeys.v10315, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove217), (EN.Certificate.SharedKeys.v10538, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v10940, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (EN.Certificate.SharedKeys.v11009, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11210, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11435, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (3133191) 33554432, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01316, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v05002, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove151), (EN.Certificate.SharedKeys.v05512, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove124), (EN.Certificate.SharedKeys.v06222, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove139), (EN.Certificate.SharedKeys.v06676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (EN.Certificate.SharedKeys.v07434, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove152), (EN.Certificate.SharedKeys.v08358, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (EN.Certificate.SharedKeys.v09100, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (EN.Certificate.SharedKeys.v09231, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v09749, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove147), (EN.Certificate.SharedKeys.v09870, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (EN.Certificate.SharedKeys.v10283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (EN.Certificate.SharedKeys.v10489, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v10940, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (EN.Certificate.SharedKeys.v11009, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11210, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11435, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (6981801) 67108864, #[(⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01313, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v05020, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove219), (EN.Certificate.SharedKeys.v05554, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove126), (EN.Certificate.SharedKeys.v06264, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove140), (EN.Certificate.SharedKeys.v06717, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (EN.Certificate.SharedKeys.v07434, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove152), (EN.Certificate.SharedKeys.v08358, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (EN.Certificate.SharedKeys.v09100, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (EN.Certificate.SharedKeys.v09231, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v09766, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove218), (EN.Certificate.SharedKeys.v09912, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (EN.Certificate.SharedKeys.v10315, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove217), (EN.Certificate.SharedKeys.v10538, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v10940, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (EN.Certificate.SharedKeys.v11009, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11210, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11435, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4477615) 67108864, #[(⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07023, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v16774, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove154), (EN.Certificate.SharedKeys.v17453, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (EN.Certificate.SharedKeys.v18941, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (EN.Certificate.SharedKeys.v20035, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v19897, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove158), (EN.Certificate.SharedKeys.v20213, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23528, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v24481, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove162), (EN.Certificate.SharedKeys.v25056, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v25985, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v28137, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v27613, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove220), (EN.Certificate.SharedKeys.v28665, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32221, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32720, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v24489, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove170), (EN.Certificate.SharedKeys.v25057, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v25986, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v28138, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v27620, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28674, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32222, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32721, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v28080, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v34724, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v30305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v34893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v34911, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34991, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v35033, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-9474313) 33554432, #[(⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07022, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v17026, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove186), (EN.Certificate.SharedKeys.v17453, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (EN.Certificate.SharedKeys.v18967, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (EN.Certificate.SharedKeys.v20035, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v20104, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove188), (EN.Certificate.SharedKeys.v20213, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23649, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v24697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove190), (EN.Certificate.SharedKeys.v25056, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v26067, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28137, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v28434, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28665, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32588, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32720, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v24698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove194), (EN.Certificate.SharedKeys.v25057, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v26069, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28138, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v28443, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28674, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32589, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32721, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v30400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34724, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v30496, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v34949, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34991, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v35075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (389187) 16777216, #[(⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07021, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v17655, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove202), (EN.Certificate.SharedKeys.v18941, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (EN.Certificate.SharedKeys.v18967, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (EN.Certificate.SharedKeys.v20035, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v23483, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove203), (EN.Certificate.SharedKeys.v23528, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23649, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v19020, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove204), (EN.Certificate.SharedKeys.v25985, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v26067, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28137, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v32129, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32221, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32588, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32720, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v19023, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove206), (EN.Certificate.SharedKeys.v25986, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v26069, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28138, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v32130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32222, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32589, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32721, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v20809, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30496, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v33101, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35033, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (74765) 2097152, #[(⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07020, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v18931, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove210), (EN.Certificate.SharedKeys.v19897, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove158), (EN.Certificate.SharedKeys.v20104, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove188), (EN.Certificate.SharedKeys.v20213, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23483, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove203), (EN.Certificate.SharedKeys.v23528, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23649, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v27446, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove211), (EN.Certificate.SharedKeys.v27613, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove220), (EN.Certificate.SharedKeys.v28434, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28665, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32129, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32221, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32588, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32720, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v27450, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove212), (EN.Certificate.SharedKeys.v27620, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28443, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28674, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32222, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32589, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32721, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v29668, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove221), (EN.Certificate.SharedKeys.v34911, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34949, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34991, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33101, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35033, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1823321) 16777216, #[(⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07019, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v18058, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove215), (EN.Certificate.SharedKeys.v24481, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove162), (EN.Certificate.SharedKeys.v24697, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove190), (EN.Certificate.SharedKeys.v25056, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v19020, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove204), (EN.Certificate.SharedKeys.v25985, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v26067, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28137, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v27446, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove211), (EN.Certificate.SharedKeys.v27613, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove220), (EN.Certificate.SharedKeys.v28434, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28665, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32129, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32221, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32588, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32720, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v20002, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove216), (EN.Certificate.SharedKeys.v28080, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v30400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34724, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v20809, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30496, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v29668, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove221), (EN.Certificate.SharedKeys.v34911, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34949, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34991, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33101, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35033, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (796829) 16777216, #[(⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07018, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v18075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove222), (EN.Certificate.SharedKeys.v24489, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove170), (EN.Certificate.SharedKeys.v24698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove194), (EN.Certificate.SharedKeys.v25057, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v19023, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove206), (EN.Certificate.SharedKeys.v25986, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v26069, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28138, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v27450, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove212), (EN.Certificate.SharedKeys.v27620, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28443, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28674, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32222, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32589, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32721, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v20002, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove216), (EN.Certificate.SharedKeys.v28080, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v30400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34724, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v20809, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30496, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34893, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v29668, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove221), (EN.Certificate.SharedKeys.v34911, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34949, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34991, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33101, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35033, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-31817) 33554432, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01404, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v04111, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove122), (EN.Certificate.SharedKeys.v04355, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove123), (EN.Certificate.SharedKeys.v05624, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove124), (EN.Certificate.SharedKeys.v06748, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (EN.Certificate.SharedKeys.v05638, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove126), (EN.Certificate.SharedKeys.v06755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (EN.Certificate.SharedKeys.v08432, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (EN.Certificate.SharedKeys.v09292, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v07237, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove130), (EN.Certificate.SharedKeys.v07771, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (EN.Certificate.SharedKeys.v09968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (EN.Certificate.SharedKeys.v10608, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v09975, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (EN.Certificate.SharedKeys.v10615, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v11059, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (5732867) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01399, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v04240, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove223), (EN.Certificate.SharedKeys.v04355, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove123), (EN.Certificate.SharedKeys.v06306, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove139), (EN.Certificate.SharedKeys.v06748, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (EN.Certificate.SharedKeys.v06320, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove140), (EN.Certificate.SharedKeys.v06755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (EN.Certificate.SharedKeys.v09136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (EN.Certificate.SharedKeys.v09292, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v07584, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove142), (EN.Certificate.SharedKeys.v07771, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (EN.Certificate.SharedKeys.v10328, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (EN.Certificate.SharedKeys.v10608, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v10335, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove144), (EN.Certificate.SharedKeys.v10615, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v11237, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3183663) 33554432, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01390, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v07028, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove146), (EN.Certificate.SharedKeys.v07237, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove130), (EN.Certificate.SharedKeys.v07584, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove142), (EN.Certificate.SharedKeys.v07771, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (EN.Certificate.SharedKeys.v09772, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove147), (EN.Certificate.SharedKeys.v09968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (EN.Certificate.SharedKeys.v10328, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (EN.Certificate.SharedKeys.v10608, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v09776, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove148), (EN.Certificate.SharedKeys.v09975, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (EN.Certificate.SharedKeys.v10335, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove144), (EN.Certificate.SharedKeys.v10615, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v10968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (EN.Certificate.SharedKeys.v11059, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11237, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2553659) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01395, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v05032, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove224), (EN.Certificate.SharedKeys.v05624, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove124), (EN.Certificate.SharedKeys.v06306, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove139), (EN.Certificate.SharedKeys.v06748, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (EN.Certificate.SharedKeys.v07465, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove152), (EN.Certificate.SharedKeys.v08432, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (EN.Certificate.SharedKeys.v09136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (EN.Certificate.SharedKeys.v09292, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v09772, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove147), (EN.Certificate.SharedKeys.v09968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (EN.Certificate.SharedKeys.v10328, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (EN.Certificate.SharedKeys.v10608, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (EN.Certificate.SharedKeys.v10968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (EN.Certificate.SharedKeys.v11059, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11237, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (4263395) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01392, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (EN.Certificate.SharedKeys.v05056, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove219), (EN.Certificate.SharedKeys.v05638, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove126), (EN.Certificate.SharedKeys.v06320, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove140), (EN.Certificate.SharedKeys.v06755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (EN.Certificate.SharedKeys.v07465, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove152), (EN.Certificate.SharedKeys.v08432, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (EN.Certificate.SharedKeys.v09136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (EN.Certificate.SharedKeys.v09292, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (EN.Certificate.SharedKeys.v09776, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove148), (EN.Certificate.SharedKeys.v09975, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (EN.Certificate.SharedKeys.v10335, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove144), (EN.Certificate.SharedKeys.v10615, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (EN.Certificate.SharedKeys.v10968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (EN.Certificate.SharedKeys.v11059, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (EN.Certificate.SharedKeys.v11237, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (EN.Certificate.SharedKeys.v11462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-171171) 16777216, #[(⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07030, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v16776, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove154), (EN.Certificate.SharedKeys.v17454, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (EN.Certificate.SharedKeys.v18943, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (EN.Certificate.SharedKeys.v20037, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v19898, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove158), (EN.Certificate.SharedKeys.v20215, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23529, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23700, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v24491, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove162), (EN.Certificate.SharedKeys.v25058, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v25988, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v28140, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v27621, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (EN.Certificate.SharedKeys.v28676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32223, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v24493, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove170), (EN.Certificate.SharedKeys.v25059, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v25990, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v28141, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v27622, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28677, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32224, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32724, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v28092, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v34727, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v30307, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v34894, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v34914, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v35034, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-12957839) 67108864, #[(⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07029, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v17017, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove186), (EN.Certificate.SharedKeys.v17454, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (EN.Certificate.SharedKeys.v18965, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (EN.Certificate.SharedKeys.v20037, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v20106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove188), (EN.Certificate.SharedKeys.v20215, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23651, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23700, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v24678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove190), (EN.Certificate.SharedKeys.v25058, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v26064, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28140, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v28445, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v24691, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove194), (EN.Certificate.SharedKeys.v25059, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v26065, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28141, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v28446, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28677, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32592, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32724, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v30399, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34727, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v30495, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34894, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v34950, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v35076, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2202613) 33554432, #[(⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07028, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v17656, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove202), (EN.Certificate.SharedKeys.v18943, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (EN.Certificate.SharedKeys.v18965, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (EN.Certificate.SharedKeys.v20037, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v23484, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove203), (EN.Certificate.SharedKeys.v23529, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23651, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23700, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v19021, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove204), (EN.Certificate.SharedKeys.v25988, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v26064, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28140, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v32131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32223, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v19024, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove206), (EN.Certificate.SharedKeys.v25990, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v26065, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28141, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v32132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32224, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32592, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32724, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v20811, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30307, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30495, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34894, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v33107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35034, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35076, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-212519) 16777216, #[(⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07027, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v18935, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove210), (EN.Certificate.SharedKeys.v19898, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove158), (EN.Certificate.SharedKeys.v20106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove188), (EN.Certificate.SharedKeys.v20215, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23484, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove203), (EN.Certificate.SharedKeys.v23529, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23651, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23700, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v27455, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove225), (EN.Certificate.SharedKeys.v27621, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (EN.Certificate.SharedKeys.v28445, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32223, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v27459, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove212), (EN.Certificate.SharedKeys.v27622, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28446, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28677, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32224, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32592, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32724, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v29672, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove213), (EN.Certificate.SharedKeys.v34914, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34950, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35034, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35076, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1062659) 33554432, #[(⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07026, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v18064, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove215), (EN.Certificate.SharedKeys.v24491, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove162), (EN.Certificate.SharedKeys.v24678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove190), (EN.Certificate.SharedKeys.v25058, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v19021, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove204), (EN.Certificate.SharedKeys.v25988, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v26064, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28140, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v27455, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove225), (EN.Certificate.SharedKeys.v27621, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (EN.Certificate.SharedKeys.v28445, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32223, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32591, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v20008, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove216), (EN.Certificate.SharedKeys.v28092, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v30399, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34727, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v20811, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30307, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30495, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34894, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v29672, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove213), (EN.Certificate.SharedKeys.v34914, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34950, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35034, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35076, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3899507) 67108864, #[(⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07025, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v18076, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove222), (EN.Certificate.SharedKeys.v24493, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove170), (EN.Certificate.SharedKeys.v24691, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove194), (EN.Certificate.SharedKeys.v25059, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v19024, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove206), (EN.Certificate.SharedKeys.v25990, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v26065, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28141, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v27459, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove212), (EN.Certificate.SharedKeys.v27622, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28446, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28677, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32224, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32592, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32724, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v20008, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove216), (EN.Certificate.SharedKeys.v28092, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v30399, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34727, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v20811, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30307, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30495, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34894, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v29672, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove213), (EN.Certificate.SharedKeys.v34914, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34950, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35034, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35076, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4007991) 67108864, #[(⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44460, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07036, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v16777, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove154), (EN.Certificate.SharedKeys.v17455, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (EN.Certificate.SharedKeys.v18940, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (EN.Certificate.SharedKeys.v20039, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v19899, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove158), (EN.Certificate.SharedKeys.v20217, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23531, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23703, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v24494, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove162), (EN.Certificate.SharedKeys.v25060, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v25984, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v28143, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (EN.Certificate.SharedKeys.v28679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v24494, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove170), (EN.Certificate.SharedKeys.v25060, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v25984, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v28143, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v28096, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v34728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v30304, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v34895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v34915, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34993, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v35035, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-776737) 33554432, #[(⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07035, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v17027, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove186), (EN.Certificate.SharedKeys.v17455, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (EN.Certificate.SharedKeys.v18964, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (EN.Certificate.SharedKeys.v20039, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v20108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove188), (EN.Certificate.SharedKeys.v20217, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23654, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23703, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v24699, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove190), (EN.Certificate.SharedKeys.v25060, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v26063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28143, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v28448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v24699, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove194), (EN.Certificate.SharedKeys.v25060, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (EN.Certificate.SharedKeys.v26063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28143, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v28448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v30398, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v30493, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v34951, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34993, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v35077, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1224519) 67108864, #[(⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07034, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v17654, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove202), (EN.Certificate.SharedKeys.v18940, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (EN.Certificate.SharedKeys.v18964, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (EN.Certificate.SharedKeys.v20039, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (EN.Certificate.SharedKeys.v23485, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove203), (EN.Certificate.SharedKeys.v23531, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23654, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23703, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v19019, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove204), (EN.Certificate.SharedKeys.v25984, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v26063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28143, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v32136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v19019, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove206), (EN.Certificate.SharedKeys.v25984, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (EN.Certificate.SharedKeys.v26063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (EN.Certificate.SharedKeys.v28143, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (EN.Certificate.SharedKeys.v32136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v20808, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30304, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30493, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v33114, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35035, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35077, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2924927) 33554432, #[(⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07033, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (EN.Certificate.SharedKeys.v18923, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove210), (EN.Certificate.SharedKeys.v19899, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove158), (EN.Certificate.SharedKeys.v20108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove188), (EN.Certificate.SharedKeys.v20217, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (EN.Certificate.SharedKeys.v23485, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove203), (EN.Certificate.SharedKeys.v23531, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (EN.Certificate.SharedKeys.v23654, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (EN.Certificate.SharedKeys.v23703, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (EN.Certificate.SharedKeys.v27458, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove211), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (EN.Certificate.SharedKeys.v28448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v27458, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove212), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (EN.Certificate.SharedKeys.v28448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (EN.Certificate.SharedKeys.v28679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (EN.Certificate.SharedKeys.v32136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (EN.Certificate.SharedKeys.v32596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (EN.Certificate.SharedKeys.v32728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (EN.Certificate.SharedKeys.v29674, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove213), (EN.Certificate.SharedKeys.v34915, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34951, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34993, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33114, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35035, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35077, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (96483) 2097152, #[(⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07032, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove214), (EN.Certificate.SharedKeys.v18074, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove215), (EN.Certificate.SharedKeys.v24494, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove162), (EN.Certificate.SharedKeys.v24699, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove190), (EN.Certificate.SharedKeys.v25060, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (EN.Certificate.SharedKeys.v19019, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove204), (EN.Certificate.SharedKeys.v25984, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (EN.Certificate.SharedKeys.v26063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (EN.Certificate.SharedKeys.v28143, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (EN.Certificate.SharedKeys.v27458, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove211), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (EN.Certificate.SharedKeys.v28448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (EN.Certificate.SharedKeys.v28679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (EN.Certificate.SharedKeys.v32136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (EN.Certificate.SharedKeys.v32596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (EN.Certificate.SharedKeys.v32728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (EN.Certificate.SharedKeys.v20011, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove216), (EN.Certificate.SharedKeys.v28096, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (EN.Certificate.SharedKeys.v30398, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (EN.Certificate.SharedKeys.v34728, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (EN.Certificate.SharedKeys.v20808, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (EN.Certificate.SharedKeys.v30304, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (EN.Certificate.SharedKeys.v30493, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (EN.Certificate.SharedKeys.v34895, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (EN.Certificate.SharedKeys.v29674, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove213), (EN.Certificate.SharedKeys.v34915, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (EN.Certificate.SharedKeys.v34951, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (EN.Certificate.SharedKeys.v34993, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (EN.Certificate.SharedKeys.v33114, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (EN.Certificate.SharedKeys.v35035, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (EN.Certificate.SharedKeys.v35077, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (EN.Certificate.SharedKeys.v35128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (96483) 2097152, #[(⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-6527921) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00477, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove226), (EN.Certificate.SharedKeys.v01287, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove227), (EN.Certificate.SharedKeys.v02559, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove228), (EN.Certificate.SharedKeys.v02635, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove229), (EN.Certificate.SharedKeys.v03095, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove230), (EN.Certificate.SharedKeys.v01705, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove231), (EN.Certificate.SharedKeys.v03104, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove232), (EN.Certificate.SharedKeys.v03229, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove233), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove234)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08240
end
