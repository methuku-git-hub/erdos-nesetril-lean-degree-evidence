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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-642993) 33554432, #[(⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06958, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v17271, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove108), (EN.Certificate.SharedKeys.v17442, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v19702, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19880, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v19702, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19880, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v24391, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24446, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v27163, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27271, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v27163, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27271, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v31218, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31275, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25470, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove3), (EN.Certificate.SharedKeys.v25561, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v29451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29620, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v29451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29620, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31955, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32013, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33061, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v34248, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34353, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34248, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34353, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34626, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2586673) 67108864, #[(⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06957, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove90), (EN.Certificate.SharedKeys.v18596, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (EN.Certificate.SharedKeys.v18819, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove113), (EN.Certificate.SharedKeys.v19702, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19880, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v22869, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23153, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26258, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26412, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27163, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27271, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v30688, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31218, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31275, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28743, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28887, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29620, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v31564, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31612, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31955, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32013, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33710, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33801, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34248, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34353, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34495, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34567, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34626, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2586673) 67108864, #[(⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2883) 524288, #[(⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06956, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v22013, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (EN.Certificate.SharedKeys.v22468, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24391, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24446, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v26258, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26412, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27163, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27271, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26258, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26412, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27163, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27271, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30688, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30735, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31218, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31275, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v32448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32506, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v32992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33061, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33710, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33801, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34248, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34353, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33710, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33801, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34248, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34353, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34495, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34567, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34626, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-160071) 67108864, #[(⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06955, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v25098, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (EN.Certificate.SharedKeys.v25283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25470, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove3), (EN.Certificate.SharedKeys.v25561, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28743, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28887, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29620, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28743, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28887, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29620, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31564, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31612, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31955, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32013, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32506, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v32992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33061, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33710, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33801, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34248, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34353, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33710, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33801, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34248, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34353, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34495, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34567, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34626, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (283715) 67108864, #[(⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06965, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v16665, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove64), (EN.Certificate.SharedKeys.v17443, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v18818, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (EN.Certificate.SharedKeys.v19881, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v18818, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove68), (EN.Certificate.SharedKeys.v19881, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23154, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v22471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24447, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26413, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26413, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove76), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25563, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28890, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28890, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31615, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v32016, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32507, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33062, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33802, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33802, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34568, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34677, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1083057) 67108864, #[(⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06964, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v17275, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove82), (EN.Certificate.SharedKeys.v17443, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v19703, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19881, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v19703, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19881, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23401, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v24395, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24447, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v27166, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v27166, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v31221, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove3), (EN.Certificate.SharedKeys.v25563, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v29454, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v29454, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31958, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32016, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32993, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33062, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v34249, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34249, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34627, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34677, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-43859) 16777216, #[(⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06963, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove90), (EN.Certificate.SharedKeys.v18593, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (EN.Certificate.SharedKeys.v18818, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (EN.Certificate.SharedKeys.v19703, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19881, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v22870, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23154, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23401, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26257, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26413, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (EN.Certificate.SharedKeys.v27166, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v30691, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31221, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28746, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28890, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29454, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v31567, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31615, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31958, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32016, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33711, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33802, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34249, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34496, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34568, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34627, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34677, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-43859) 16777216, #[(⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (108341) 33554432, #[(⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06962, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v22016, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (EN.Certificate.SharedKeys.v22471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24395, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24447, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26257, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26413, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (EN.Certificate.SharedKeys.v27166, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26257, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26413, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove76), (EN.Certificate.SharedKeys.v27166, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30691, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31221, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v32449, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32507, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v32993, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33062, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33711, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33802, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34249, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33711, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33802, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34249, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34496, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34568, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34627, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34677, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (753533) 67108864, #[(⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06961, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v25100, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (EN.Certificate.SharedKeys.v25285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove3), (EN.Certificate.SharedKeys.v25563, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28746, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28890, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29454, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28746, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28890, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29454, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31567, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31615, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31958, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32016, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32449, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32507, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v32993, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33062, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33711, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33802, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34249, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33711, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33802, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34249, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34496, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34568, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34627, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34677, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1018863) 67108864, #[(⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03349, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06972, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove49), (EN.Certificate.SharedKeys.v08161, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10876, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove50), (EN.Certificate.SharedKeys.v11640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10897, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove51), (EN.Certificate.SharedKeys.v11685, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14247, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14423, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13369, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14556, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v15049, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove102), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-652845) 33554432, #[(⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03354, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06860, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v08161, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10730, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v11640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10797, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v11685, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14423, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13237, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v14556, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v14884, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15019, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove102), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-400181) 67108864, #[(⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03348, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v08912, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove58), (EN.Certificate.SharedKeys.v10730, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v10876, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove50), (EN.Certificate.SharedKeys.v11640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v13418, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove111), (EN.Certificate.SharedKeys.v14107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14247, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14423, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14884, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15049, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-113055) 33554432, #[(⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03347, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v09052, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove105), (EN.Certificate.SharedKeys.v10797, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v10897, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove51), (EN.Certificate.SharedKeys.v11685, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v13418, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove111), (EN.Certificate.SharedKeys.v14107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14247, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14423, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v14041, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v15019, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove102), (EN.Certificate.SharedKeys.v15456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-498321) 33554432, #[(⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03346, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v12105, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove62), (EN.Certificate.SharedKeys.v13237, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v13369, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14556, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v13829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14884, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15049, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v14041, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v15019, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove102), (EN.Certificate.SharedKeys.v15456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15638, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1100699) 67108864, #[(⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06972, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v16666, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove64), (EN.Certificate.SharedKeys.v17444, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v18820, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove113), (EN.Certificate.SharedKeys.v19882, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v18823, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove114), (EN.Certificate.SharedKeys.v19886, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23156, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23473, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v22479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26415, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove118), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25299, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25575, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28898, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29639, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28904, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29645, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31616, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v32021, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32517, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33078, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33821, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34381, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33825, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34586, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-250013) 16777216, #[(⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06971, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v17259, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove108), (EN.Certificate.SharedKeys.v17444, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v19705, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19882, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v19711, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19886, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23403, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23473, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v24401, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v27168, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v27186, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove118), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25457, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25575, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v29470, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29639, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v29476, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29645, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31972, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32021, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33009, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33078, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v34276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34381, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34280, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34628, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-55735) 4194304, #[(⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06970, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v18597, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (EN.Certificate.SharedKeys.v18820, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove113), (EN.Certificate.SharedKeys.v19705, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19882, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v22872, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23156, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23403, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23473, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26261, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26415, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27168, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v30692, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28754, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28898, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29470, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29639, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v31574, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31616, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31972, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32021, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33730, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33821, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34381, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34514, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34586, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34628, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-414261) 33554432, #[(⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06969, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v18609, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove110), (EN.Certificate.SharedKeys.v18823, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove114), (EN.Certificate.SharedKeys.v19711, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19886, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v22872, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23156, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23403, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23473, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27186, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove118), (EN.Certificate.SharedKeys.v30692, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28760, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28904, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29476, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29645, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31574, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31616, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31972, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32021, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33734, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33825, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34280, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34514, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34586, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34628, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-802137) 67108864, #[(⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v22024, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (EN.Certificate.SharedKeys.v22479, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24401, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26261, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26415, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27168, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27186, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove118), (EN.Certificate.SharedKeys.v30692, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30737, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v32459, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32517, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33009, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33078, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33730, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33821, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34381, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33734, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33825, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34280, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34514, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34586, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34628, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-92485) 8388608, #[(⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06967, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v25114, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (EN.Certificate.SharedKeys.v25299, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25457, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25575, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28754, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28898, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29470, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29639, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28760, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28904, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29476, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29645, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31574, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31616, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31972, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32021, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32459, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32517, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33009, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33078, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33730, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33821, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34381, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33734, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33825, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34280, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34514, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34586, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34628, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-225461) 67108864, #[(⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03366, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06978, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove49), (EN.Certificate.SharedKeys.v08166, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove50), (EN.Certificate.SharedKeys.v11647, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove51), (EN.Certificate.SharedKeys.v11647, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14253, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14429, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13375, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14566, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v15063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15644, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15747, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-332161) 67108864, #[(⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03370, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06866, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v08166, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v11647, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v11647, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14113, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14429, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13243, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v14566, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v14910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v14910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15574, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15747, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-142629) 67108864, #[(⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03365, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove57), (EN.Certificate.SharedKeys.v08946, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove58), (EN.Certificate.SharedKeys.v10742, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v10883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove50), (EN.Certificate.SharedKeys.v11647, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v13424, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove59), (EN.Certificate.SharedKeys.v14113, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14253, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14429, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13884, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove61), (EN.Certificate.SharedKeys.v15574, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15644, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15747, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-142629) 67108864, #[(⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1766393) 67108864, #[(⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v12111, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove62), (EN.Certificate.SharedKeys.v13243, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v13375, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14566, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v13884, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v13884, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v14910, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove61), (EN.Certificate.SharedKeys.v15574, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15644, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15747, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-620257) 67108864, #[(⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06978, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v16667, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove64), (EN.Certificate.SharedKeys.v17445, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v18821, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove113), (EN.Certificate.SharedKeys.v19883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v18821, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove114), (EN.Certificate.SharedKeys.v19883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23157, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23474, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v22480, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24450, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30738, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25300, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25576, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28899, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28899, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31617, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v32022, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32518, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33079, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33822, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33822, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-318157) 33554432, #[(⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06977, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v17260, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove108), (EN.Certificate.SharedKeys.v17445, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v19706, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v19706, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23404, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23474, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v24402, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24450, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v27171, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v27171, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v31229, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25458, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25576, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v29471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v29471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31973, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32022, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33010, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33079, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v34277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34629, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-15443) 67108864, #[(⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06976, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove90), (EN.Certificate.SharedKeys.v18600, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (EN.Certificate.SharedKeys.v18821, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove113), (EN.Certificate.SharedKeys.v19706, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v22873, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23157, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23404, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23474, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26265, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27171, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v30693, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30738, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31229, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28899, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v31575, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31617, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31973, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32022, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33731, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33822, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34515, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34629, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-15443) 67108864, #[(⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-461045) 16777216, #[(⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06975, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v22025, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (EN.Certificate.SharedKeys.v22480, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24402, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24450, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26265, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27171, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26265, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27171, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30693, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30738, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31229, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v32460, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32518, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33010, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33079, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33731, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33822, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33731, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33822, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34515, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34629, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-313733) 16777216, #[(⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06974, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v25115, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (EN.Certificate.SharedKeys.v25300, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25458, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25576, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28899, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28755, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28899, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29471, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29640, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31575, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31617, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31973, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32022, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32460, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32518, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33010, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33079, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33731, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33822, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33731, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33822, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34515, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34587, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34629, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34679, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1124905) 67108864, #[(⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03386, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06985, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove49), (EN.Certificate.SharedKeys.v08173, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10890, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove50), (EN.Certificate.SharedKeys.v11653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10904, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove51), (EN.Certificate.SharedKeys.v11698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14260, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14435, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13337, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14561, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove42), (EN.Certificate.SharedKeys.v15056, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15082, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15369, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15753, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-251659) 33554432, #[(⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03391, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06873, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v08173, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10749, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v11653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10803, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v11698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14435, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13155, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v14561, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove42), (EN.Certificate.SharedKeys.v14896, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v14971, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15369, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15753, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-291263) 67108864, #[(⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03385, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v08953, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove58), (EN.Certificate.SharedKeys.v10749, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v10890, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove50), (EN.Certificate.SharedKeys.v11653, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v13431, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove59), (EN.Certificate.SharedKeys.v14127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14260, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14435, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13856, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14896, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15056, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15469, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove61), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15753, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-593863) 16777216, #[(⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03384, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v09059, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove105), (EN.Certificate.SharedKeys.v10803, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v10904, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove51), (EN.Certificate.SharedKeys.v11698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v13431, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove59), (EN.Certificate.SharedKeys.v14127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14260, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14435, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13995, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v14971, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15082, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15369, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15469, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove61), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15753, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1364089) 67108864, #[(⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03383, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v12046, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove62), (EN.Certificate.SharedKeys.v13155, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v13337, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14561, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove42), (EN.Certificate.SharedKeys.v13856, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14896, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15056, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15305, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v13995, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v14971, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15082, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15369, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15469, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove61), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15651, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15753, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (47685) 33554432, #[(⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06985, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v16668, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove64), (EN.Certificate.SharedKeys.v17446, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v18822, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove113), (EN.Certificate.SharedKeys.v19884, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v18824, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove114), (EN.Certificate.SharedKeys.v19888, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23158, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23475, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v22474, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24449, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v26416, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26420, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25301, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25577, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28900, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29641, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28905, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29646, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31618, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v32023, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32519, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33080, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33823, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34383, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33826, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34588, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34680, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (72487) 67108864, #[(⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06984, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v17261, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove108), (EN.Certificate.SharedKeys.v17446, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v19708, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19884, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v19713, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19888, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23406, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23475, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v24397, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24449, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v27170, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v27182, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25460, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25577, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v29472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29641, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v29477, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29646, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31974, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32023, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33011, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33080, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v34278, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34383, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34630, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34680, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-798189) 67108864, #[(⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06983, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v18601, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (EN.Certificate.SharedKeys.v18822, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove113), (EN.Certificate.SharedKeys.v19708, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19884, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v22874, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23158, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23406, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23475, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26264, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26416, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27170, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v30694, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28756, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28900, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29641, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v31576, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31618, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31974, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32023, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33732, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33823, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34278, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34383, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34516, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34588, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34630, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34680, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-147877) 33554432, #[(⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06982, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v18610, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove110), (EN.Certificate.SharedKeys.v18824, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove114), (EN.Certificate.SharedKeys.v19713, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19888, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v22874, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23158, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23406, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23475, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26420, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27182, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30694, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28905, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29477, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29646, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31576, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31618, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31974, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32023, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33735, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33826, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34516, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34588, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34630, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34680, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-891763) 67108864, #[(⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06981, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v22019, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (EN.Certificate.SharedKeys.v22474, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24397, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24449, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v26264, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26416, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27170, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26277, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26420, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27182, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30694, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30739, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v32461, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32519, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33011, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33080, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33732, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33823, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34278, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34383, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33735, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33826, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34516, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34588, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34630, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34680, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1147027) 67108864, #[(⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06980, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v25116, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (EN.Certificate.SharedKeys.v25301, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25460, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25577, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28756, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28900, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29641, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28905, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29477, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29646, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31576, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31618, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31974, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32023, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32461, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32519, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33011, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33080, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33732, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33823, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34278, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34383, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33735, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33826, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34516, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34588, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34630, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34680, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-540281) 33554432, #[(⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03457, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove49), (EN.Certificate.SharedKeys.v08195, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove97), (EN.Certificate.SharedKeys.v11678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10909, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove51), (EN.Certificate.SharedKeys.v11723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14267, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14458, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14585, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v15063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove100), (EN.Certificate.SharedKeys.v15350, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15113, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove102), (EN.Certificate.SharedKeys.v15676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-231375) 16777216, #[(⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06908, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v08195, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10770, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v11678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10815, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v11723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14155, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14458, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v14585, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v14931, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15350, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15037, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove102), (EN.Certificate.SharedKeys.v15607, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-595993) 67108864, #[(⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03456, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v08925, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove58), (EN.Certificate.SharedKeys.v10770, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v10883, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove97), (EN.Certificate.SharedKeys.v11678, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v13397, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove111), (EN.Certificate.SharedKeys.v14155, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14267, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14458, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13842, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14931, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove100), (EN.Certificate.SharedKeys.v15350, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15429, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15607, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-432101) 67108864, #[(⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03455, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v08992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove105), (EN.Certificate.SharedKeys.v10815, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v10909, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove51), (EN.Certificate.SharedKeys.v11723, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v13397, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove111), (EN.Certificate.SharedKeys.v14155, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14267, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14458, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13929, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v15037, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15113, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove102), (EN.Certificate.SharedKeys.v15429, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15607, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3085947) 67108864, #[(⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03454, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v12129, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove62), (EN.Certificate.SharedKeys.v13285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v13382, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14585, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (EN.Certificate.SharedKeys.v13842, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14931, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15063, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove100), (EN.Certificate.SharedKeys.v15350, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v13929, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v15037, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15113, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15400, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove102), (EN.Certificate.SharedKeys.v15429, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (EN.Certificate.SharedKeys.v15607, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15676, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15777, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-123387) 16777216, #[(⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06992, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v16669, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove64), (EN.Certificate.SharedKeys.v17447, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v18821, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (EN.Certificate.SharedKeys.v19885, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v18825, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove114), (EN.Certificate.SharedKeys.v19889, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23159, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23476, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v22481, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (EN.Certificate.SharedKeys.v27279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26425, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove118), (EN.Certificate.SharedKeys.v30743, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25303, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25579, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28903, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29644, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28908, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29649, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31622, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v32027, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32520, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33081, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33824, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34384, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33827, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34681, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-52791) 16777216, #[(⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06991, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v17267, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove108), (EN.Certificate.SharedKeys.v17447, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v19709, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19885, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v19714, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19889, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23407, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23476, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v24405, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v27173, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v27188, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove118), (EN.Certificate.SharedKeys.v31234, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25466, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25579, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v29475, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29644, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v29480, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29649, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31978, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32027, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33012, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33081, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v34279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34384, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34631, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34681, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-179333) 33554432, #[(⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06990, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v18598, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (EN.Certificate.SharedKeys.v18821, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (EN.Certificate.SharedKeys.v19709, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19885, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v22875, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23159, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23407, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23476, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26263, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (EN.Certificate.SharedKeys.v27173, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v30698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30743, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31234, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28759, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28903, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29475, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29644, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v31580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31622, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31978, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32027, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33733, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33824, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34384, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34517, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34631, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34681, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-391895) 67108864, #[(⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06989, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v18604, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove110), (EN.Certificate.SharedKeys.v18825, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove114), (EN.Certificate.SharedKeys.v19714, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19889, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v22875, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23159, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23407, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23476, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26274, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26425, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27188, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove118), (EN.Certificate.SharedKeys.v30698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30743, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31234, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28764, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28908, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29480, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29649, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31622, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31978, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32027, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33827, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34517, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34631, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34681, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-463957) 67108864, #[(⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06988, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v22026, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (EN.Certificate.SharedKeys.v22481, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24405, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24451, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (EN.Certificate.SharedKeys.v26263, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26417, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (EN.Certificate.SharedKeys.v27173, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26274, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (EN.Certificate.SharedKeys.v26425, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27188, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27285, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove118), (EN.Certificate.SharedKeys.v30698, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30743, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31234, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31287, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v32462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32520, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33012, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33081, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33733, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33824, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34384, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33827, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34517, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34631, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34681, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-873149) 33554432, #[(⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06987, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v25118, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (EN.Certificate.SharedKeys.v25303, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25466, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25579, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28759, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28903, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29475, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29644, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28764, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (EN.Certificate.SharedKeys.v28908, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29480, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29649, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31622, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31978, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32027, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32462, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (EN.Certificate.SharedKeys.v32520, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33012, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33081, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33733, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33824, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34279, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34384, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (EN.Certificate.SharedKeys.v33827, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34282, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34517, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34631, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34681, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1162391) 67108864, #[(⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03474, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06998, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove49), (EN.Certificate.SharedKeys.v08201, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10923, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove50), (EN.Certificate.SharedKeys.v11736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10923, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove51), (EN.Certificate.SharedKeys.v11736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14287, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14469, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13324, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14556, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove42), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15782, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1002497) 67108864, #[(⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03478, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v06914, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v08201, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove34), (EN.Certificate.SharedKeys.v10829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v11736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v10829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove37), (EN.Certificate.SharedKeys.v11736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove38), (EN.Certificate.SharedKeys.v14213, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14469, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13142, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v14556, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove42), (EN.Certificate.SharedKeys.v14959, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v14959, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15612, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15782, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-54739) 8388608, #[(⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03473, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove57), (EN.Certificate.SharedKeys.v09079, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove58), (EN.Certificate.SharedKeys.v10829, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (EN.Certificate.SharedKeys.v10923, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove50), (EN.Certificate.SharedKeys.v11736, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (EN.Certificate.SharedKeys.v13447, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove59), (EN.Certificate.SharedKeys.v14213, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (EN.Certificate.SharedKeys.v14287, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (EN.Certificate.SharedKeys.v14469, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (EN.Certificate.SharedKeys.v13968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14959, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v15489, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove61), (EN.Certificate.SharedKeys.v15612, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15782, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-54739) 8388608, #[(⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-263165) 33554432, #[(⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (EN.Certificate.SharedKeys.v12022, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove62), (EN.Certificate.SharedKeys.v13142, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (EN.Certificate.SharedKeys.v13324, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (EN.Certificate.SharedKeys.v14556, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove42), (EN.Certificate.SharedKeys.v13968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (EN.Certificate.SharedKeys.v14959, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove54), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (EN.Certificate.SharedKeys.v13968, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (EN.Certificate.SharedKeys.v14959, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (EN.Certificate.SharedKeys.v15075, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove55), (EN.Certificate.SharedKeys.v15364, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (EN.Certificate.SharedKeys.v15489, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove61), (EN.Certificate.SharedKeys.v15612, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (EN.Certificate.SharedKeys.v15682, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (EN.Certificate.SharedKeys.v15782, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-652793) 67108864, #[(⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06998, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v16670, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove64), (EN.Certificate.SharedKeys.v17448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v18827, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove113), (EN.Certificate.SharedKeys.v19891, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v18827, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove114), (EN.Certificate.SharedKeys.v19891, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23162, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23478, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v22472, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (EN.Certificate.SharedKeys.v24448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove116), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25304, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (EN.Certificate.SharedKeys.v25580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v28909, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29650, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v28909, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (EN.Certificate.SharedKeys.v29650, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v32028, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v32521, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (EN.Certificate.SharedKeys.v33082, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v33828, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v33828, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34590, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34682, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-322135) 33554432, #[(⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06997, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (EN.Certificate.SharedKeys.v17268, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove108), (EN.Certificate.SharedKeys.v17448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (EN.Certificate.SharedKeys.v19720, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19891, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v19720, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (EN.Certificate.SharedKeys.v19891, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (EN.Certificate.SharedKeys.v23414, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23478, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v24396, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (EN.Certificate.SharedKeys.v24448, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove73), (EN.Certificate.SharedKeys.v27181, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v27181, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (EN.Certificate.SharedKeys.v31235, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v25473, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove109), (EN.Certificate.SharedKeys.v25580, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (EN.Certificate.SharedKeys.v29481, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29650, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v29481, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (EN.Certificate.SharedKeys.v29650, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (EN.Certificate.SharedKeys.v31979, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32028, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33013, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (EN.Certificate.SharedKeys.v33082, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (EN.Certificate.SharedKeys.v34632, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34682, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-194223) 67108864, #[(⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06996, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove90), (EN.Certificate.SharedKeys.v18611, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (EN.Certificate.SharedKeys.v18827, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove113), (EN.Certificate.SharedKeys.v19720, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (EN.Certificate.SharedKeys.v19891, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (EN.Certificate.SharedKeys.v22878, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (EN.Certificate.SharedKeys.v23162, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (EN.Certificate.SharedKeys.v23414, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (EN.Certificate.SharedKeys.v23478, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (EN.Certificate.SharedKeys.v26276, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (EN.Certificate.SharedKeys.v26419, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove115), (EN.Certificate.SharedKeys.v27181, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (EN.Certificate.SharedKeys.v27281, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (EN.Certificate.SharedKeys.v30699, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (EN.Certificate.SharedKeys.v30744, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (EN.Certificate.SharedKeys.v31235, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (EN.Certificate.SharedKeys.v31288, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (EN.Certificate.SharedKeys.v28765, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (EN.Certificate.SharedKeys.v28909, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (EN.Certificate.SharedKeys.v29481, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (EN.Certificate.SharedKeys.v29650, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (EN.Certificate.SharedKeys.v31581, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (EN.Certificate.SharedKeys.v31623, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (EN.Certificate.SharedKeys.v31979, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (EN.Certificate.SharedKeys.v32028, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (EN.Certificate.SharedKeys.v33737, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (EN.Certificate.SharedKeys.v33828, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (EN.Certificate.SharedKeys.v34518, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (EN.Certificate.SharedKeys.v34590, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (EN.Certificate.SharedKeys.v34632, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (EN.Certificate.SharedKeys.v34682, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-194223) 67108864, #[(⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08176
end
