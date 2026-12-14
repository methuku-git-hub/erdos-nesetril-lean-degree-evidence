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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07872
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767
public import ENReplay.Keys.P014

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-31883) 33554432, #[(⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06791, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v17244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove1), (EN.Certificate.SharedKeys.v17413, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove2), (EN.Certificate.SharedKeys.v19643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove3), (EN.Certificate.SharedKeys.v19834, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v19648, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove5), (EN.Certificate.SharedKeys.v19838, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove6), (EN.Certificate.SharedKeys.v23356, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove7), (EN.Certificate.SharedKeys.v23442, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v24357, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove9), (EN.Certificate.SharedKeys.v24427, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove10), (EN.Certificate.SharedKeys.v27095, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27228, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v27110, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove13), (EN.Certificate.SharedKeys.v27234, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove14), (EN.Certificate.SharedKeys.v31180, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v25437, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove17), (EN.Certificate.SharedKeys.v25521, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v29397, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29553, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v29402, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove21), (EN.Certificate.SharedKeys.v29558, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31924, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31986, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32896, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32954, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v34097, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34188, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v34100, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34191, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34517, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (54761) 8388608, #[(⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06790, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v18498, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove33), (EN.Certificate.SharedKeys.v18777, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove34), (EN.Certificate.SharedKeys.v19643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove3), (EN.Certificate.SharedKeys.v19834, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v22833, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove35), (EN.Certificate.SharedKeys.v23108, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove36), (EN.Certificate.SharedKeys.v23356, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove7), (EN.Certificate.SharedKeys.v23442, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v26142, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove37), (EN.Certificate.SharedKeys.v26363, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27095, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27228, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v30654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove39), (EN.Certificate.SharedKeys.v30706, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31180, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v28693, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove41), (EN.Certificate.SharedKeys.v28825, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29397, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29553, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v31536, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove43), (EN.Certificate.SharedKeys.v31588, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31924, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31986, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v33577, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34097, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34188, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v34418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34456, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34517, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1486053) 67108864, #[(⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06789, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v18504, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove49), (EN.Certificate.SharedKeys.v18783, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove50), (EN.Certificate.SharedKeys.v19648, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove5), (EN.Certificate.SharedKeys.v19838, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove6), (EN.Certificate.SharedKeys.v22833, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove35), (EN.Certificate.SharedKeys.v23108, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove36), (EN.Certificate.SharedKeys.v23356, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove7), (EN.Certificate.SharedKeys.v23442, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v26153, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove51), (EN.Certificate.SharedKeys.v26374, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove52), (EN.Certificate.SharedKeys.v27110, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove13), (EN.Certificate.SharedKeys.v27234, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove14), (EN.Certificate.SharedKeys.v30654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove39), (EN.Certificate.SharedKeys.v30706, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31180, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v28698, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove53), (EN.Certificate.SharedKeys.v28830, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove54), (EN.Certificate.SharedKeys.v29402, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove21), (EN.Certificate.SharedKeys.v29558, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31536, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove43), (EN.Certificate.SharedKeys.v31588, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31924, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31986, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v33580, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove55), (EN.Certificate.SharedKeys.v33658, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34100, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34191, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34456, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34517, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-667747) 33554432, #[(⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06788, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v21956, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove57), (EN.Certificate.SharedKeys.v22394, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove58), (EN.Certificate.SharedKeys.v24357, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove9), (EN.Certificate.SharedKeys.v24427, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove10), (EN.Certificate.SharedKeys.v26142, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove37), (EN.Certificate.SharedKeys.v26363, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27095, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27228, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v26153, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove51), (EN.Certificate.SharedKeys.v26374, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove52), (EN.Certificate.SharedKeys.v27110, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove13), (EN.Certificate.SharedKeys.v27234, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove14), (EN.Certificate.SharedKeys.v30654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove39), (EN.Certificate.SharedKeys.v30706, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31180, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v32366, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove59), (EN.Certificate.SharedKeys.v32414, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32896, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32954, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33577, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34097, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34188, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33580, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove55), (EN.Certificate.SharedKeys.v33658, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34100, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34191, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34456, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34517, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06786 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (593449) 67108864, #[(⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06787, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v25079, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove61), (EN.Certificate.SharedKeys.v25263, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove62), (EN.Certificate.SharedKeys.v25437, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove17), (EN.Certificate.SharedKeys.v25521, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v28693, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove41), (EN.Certificate.SharedKeys.v28825, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29397, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29553, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v28698, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove53), (EN.Certificate.SharedKeys.v28830, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove54), (EN.Certificate.SharedKeys.v29402, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove21), (EN.Certificate.SharedKeys.v29558, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31536, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove43), (EN.Certificate.SharedKeys.v31588, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31924, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31986, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32366, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove59), (EN.Certificate.SharedKeys.v32414, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32896, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32954, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33577, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34097, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34188, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33580, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove55), (EN.Certificate.SharedKeys.v33658, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34100, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34191, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34456, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34517, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34589, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3204833) 67108864, #[(⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03228, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove63), (EN.Certificate.SharedKeys.v06798, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove64), (EN.Certificate.SharedKeys.v08111, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove65), (EN.Certificate.SharedKeys.v10725, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove66), (EN.Certificate.SharedKeys.v11581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove67), (EN.Certificate.SharedKeys.v10725, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove68), (EN.Certificate.SharedKeys.v11581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove69), (EN.Certificate.SharedKeys.v14011, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove70), (EN.Certificate.SharedKeys.v14377, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove71), (EN.Certificate.SharedKeys.v12965, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove72), (EN.Certificate.SharedKeys.v14495, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove73), (EN.Certificate.SharedKeys.v14861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove74), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v14861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove76), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove77), (EN.Certificate.SharedKeys.v15508, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove78), (EN.Certificate.SharedKeys.v15680, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2140735) 67108864, #[(⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03232, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove63), (EN.Certificate.SharedKeys.v06714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v08111, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove65), (EN.Certificate.SharedKeys.v10534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove80), (EN.Certificate.SharedKeys.v11581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove67), (EN.Certificate.SharedKeys.v10534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove81), (EN.Certificate.SharedKeys.v11581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove69), (EN.Certificate.SharedKeys.v13937, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove82), (EN.Certificate.SharedKeys.v14377, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove71), (EN.Certificate.SharedKeys.v12833, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove83), (EN.Certificate.SharedKeys.v14495, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove73), (EN.Certificate.SharedKeys.v14724, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove84), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v14724, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove85), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove77), (EN.Certificate.SharedKeys.v15488, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove86), (EN.Certificate.SharedKeys.v15680, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-111133) 8388608, #[(⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03227, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove87), (EN.Certificate.SharedKeys.v08469, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove88), (EN.Certificate.SharedKeys.v10534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove80), (EN.Certificate.SharedKeys.v10725, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove66), (EN.Certificate.SharedKeys.v11581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove67), (EN.Certificate.SharedKeys.v11067, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove89), (EN.Certificate.SharedKeys.v13937, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove82), (EN.Certificate.SharedKeys.v14011, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove70), (EN.Certificate.SharedKeys.v14377, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove71), (EN.Certificate.SharedKeys.v11198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove90), (EN.Certificate.SharedKeys.v14724, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove84), (EN.Certificate.SharedKeys.v14861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove74), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v11823, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove91), (EN.Certificate.SharedKeys.v15488, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove86), (EN.Certificate.SharedKeys.v15508, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove78), (EN.Certificate.SharedKeys.v15680, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-111133) 8388608, #[(⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03225 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3802631) 67108864, #[(⟨5, 254, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03226, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove63), (EN.Certificate.SharedKeys.v09090, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove92), (EN.Certificate.SharedKeys.v12833, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove83), (EN.Certificate.SharedKeys.v12965, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove72), (EN.Certificate.SharedKeys.v14495, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove73), (EN.Certificate.SharedKeys.v11198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove90), (EN.Certificate.SharedKeys.v14724, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove84), (EN.Certificate.SharedKeys.v14861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove74), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v11198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove93), (EN.Certificate.SharedKeys.v14724, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove85), (EN.Certificate.SharedKeys.v14861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove76), (EN.Certificate.SharedKeys.v15202, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove77), (EN.Certificate.SharedKeys.v11823, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove91), (EN.Certificate.SharedKeys.v15488, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove86), (EN.Certificate.SharedKeys.v15508, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove78), (EN.Certificate.SharedKeys.v15680, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-967129) 16777216, #[(⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06798, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v16638, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove94), (EN.Certificate.SharedKeys.v17414, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove2), (EN.Certificate.SharedKeys.v18790, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove34), (EN.Certificate.SharedKeys.v19840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v18790, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove50), (EN.Certificate.SharedKeys.v19840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove6), (EN.Certificate.SharedKeys.v23111, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove36), (EN.Certificate.SharedKeys.v23444, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v22385, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove58), (EN.Certificate.SharedKeys.v24424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove95), (EN.Certificate.SharedKeys.v26376, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v26376, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove52), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove96), (EN.Certificate.SharedKeys.v30707, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31243, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v25264, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove62), (EN.Certificate.SharedKeys.v25522, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v28831, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29559, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v28831, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove54), (EN.Certificate.SharedKeys.v29559, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31589, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31987, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32415, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32955, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33659, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33659, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34457, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34590, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1274177) 16777216, #[(⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06797, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v17245, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove1), (EN.Certificate.SharedKeys.v17414, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove2), (EN.Certificate.SharedKeys.v19654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove3), (EN.Certificate.SharedKeys.v19840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v19654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove5), (EN.Certificate.SharedKeys.v19840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove6), (EN.Certificate.SharedKeys.v23363, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove7), (EN.Certificate.SharedKeys.v23444, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v24348, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove9), (EN.Certificate.SharedKeys.v24424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove95), (EN.Certificate.SharedKeys.v27103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v27103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove13), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove96), (EN.Certificate.SharedKeys.v31181, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31243, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v25444, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove17), (EN.Certificate.SharedKeys.v25522, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v29403, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29559, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v29403, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove21), (EN.Certificate.SharedKeys.v29559, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31925, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31987, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32897, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32955, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34518, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34590, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2263) 262144, #[(⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06796, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove97), (EN.Certificate.SharedKeys.v18511, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove33), (EN.Certificate.SharedKeys.v18790, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove34), (EN.Certificate.SharedKeys.v19654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove3), (EN.Certificate.SharedKeys.v19840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v22836, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove35), (EN.Certificate.SharedKeys.v23111, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove36), (EN.Certificate.SharedKeys.v23363, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove7), (EN.Certificate.SharedKeys.v23444, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v26155, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove37), (EN.Certificate.SharedKeys.v26376, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v30655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove39), (EN.Certificate.SharedKeys.v30707, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31181, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31243, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v28699, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove41), (EN.Certificate.SharedKeys.v28831, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29403, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29559, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v31537, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove43), (EN.Certificate.SharedKeys.v31589, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31925, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31987, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v33581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33659, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v34419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34457, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34518, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34590, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2263) 262144, #[(⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1601377) 33554432, #[(⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06795, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v21947, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove57), (EN.Certificate.SharedKeys.v22385, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove58), (EN.Certificate.SharedKeys.v24348, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove9), (EN.Certificate.SharedKeys.v24424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove95), (EN.Certificate.SharedKeys.v26155, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove37), (EN.Certificate.SharedKeys.v26376, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v26155, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove51), (EN.Certificate.SharedKeys.v26376, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove52), (EN.Certificate.SharedKeys.v27103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove13), (EN.Certificate.SharedKeys.v27230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove96), (EN.Certificate.SharedKeys.v30655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove39), (EN.Certificate.SharedKeys.v30707, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31181, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31243, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v32367, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove59), (EN.Certificate.SharedKeys.v32415, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32897, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32955, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33659, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove55), (EN.Certificate.SharedKeys.v33659, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34457, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34518, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34590, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06793 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-9932893) 67108864, #[(⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06794, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v25080, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove61), (EN.Certificate.SharedKeys.v25264, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove62), (EN.Certificate.SharedKeys.v25444, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove17), (EN.Certificate.SharedKeys.v25522, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v28699, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove41), (EN.Certificate.SharedKeys.v28831, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29403, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29559, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v28699, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove53), (EN.Certificate.SharedKeys.v28831, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove54), (EN.Certificate.SharedKeys.v29403, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove21), (EN.Certificate.SharedKeys.v29559, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31537, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove43), (EN.Certificate.SharedKeys.v31589, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31925, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31987, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32367, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove59), (EN.Certificate.SharedKeys.v32415, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32897, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32955, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33659, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove55), (EN.Certificate.SharedKeys.v33659, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34457, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34518, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34590, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows07872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2890351) 67108864, #[(⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03256, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove63), (EN.Certificate.SharedKeys.v06804, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove64), (EN.Certificate.SharedKeys.v08131, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove65), (EN.Certificate.SharedKeys.v10683, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove66), (EN.Certificate.SharedKeys.v11593, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove67), (EN.Certificate.SharedKeys.v10683, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove68), (EN.Certificate.SharedKeys.v11593, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove69), (EN.Certificate.SharedKeys.v14017, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove70), (EN.Certificate.SharedKeys.v14387, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove71), (EN.Certificate.SharedKeys.v12984, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove72), (EN.Certificate.SharedKeys.v14530, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove73), (EN.Certificate.SharedKeys.v14810, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove74), (EN.Certificate.SharedKeys.v15231, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v14810, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove76), (EN.Certificate.SharedKeys.v15231, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove77), (EN.Certificate.SharedKeys.v15448, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove78), (EN.Certificate.SharedKeys.v15691, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (139987) 33554432, #[(⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03260, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove63), (EN.Certificate.SharedKeys.v06739, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v08131, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove65), (EN.Certificate.SharedKeys.v10555, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove80), (EN.Certificate.SharedKeys.v11593, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove67), (EN.Certificate.SharedKeys.v10555, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove81), (EN.Certificate.SharedKeys.v11593, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove69), (EN.Certificate.SharedKeys.v13956, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove82), (EN.Certificate.SharedKeys.v14387, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove71), (EN.Certificate.SharedKeys.v12871, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove83), (EN.Certificate.SharedKeys.v14530, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove73), (EN.Certificate.SharedKeys.v14756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove84), (EN.Certificate.SharedKeys.v15231, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v14756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove85), (EN.Certificate.SharedKeys.v15231, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove77), (EN.Certificate.SharedKeys.v15441, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove98), (EN.Certificate.SharedKeys.v15691, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-607283) 67108864, #[(⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove87), (EN.Certificate.SharedKeys.v08415, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove88), (EN.Certificate.SharedKeys.v10555, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove80), (EN.Certificate.SharedKeys.v10683, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove66), (EN.Certificate.SharedKeys.v11593, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove67), (EN.Certificate.SharedKeys.v10991, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove89), (EN.Certificate.SharedKeys.v13956, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove82), (EN.Certificate.SharedKeys.v14017, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove70), (EN.Certificate.SharedKeys.v14387, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove71), (EN.Certificate.SharedKeys.v11097, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove90), (EN.Certificate.SharedKeys.v14756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove84), (EN.Certificate.SharedKeys.v14810, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove74), (EN.Certificate.SharedKeys.v15231, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v11783, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove91), (EN.Certificate.SharedKeys.v15441, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove98), (EN.Certificate.SharedKeys.v15448, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove78), (EN.Certificate.SharedKeys.v15691, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-607283) 67108864, #[(⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03253 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-688441) 33554432, #[(⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03254, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove63), (EN.Certificate.SharedKeys.v09107, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove92), (EN.Certificate.SharedKeys.v12871, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove83), (EN.Certificate.SharedKeys.v12984, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove72), (EN.Certificate.SharedKeys.v14530, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove73), (EN.Certificate.SharedKeys.v11097, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove90), (EN.Certificate.SharedKeys.v14756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove84), (EN.Certificate.SharedKeys.v14810, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove74), (EN.Certificate.SharedKeys.v15231, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v11097, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove93), (EN.Certificate.SharedKeys.v14756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove85), (EN.Certificate.SharedKeys.v14810, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove76), (EN.Certificate.SharedKeys.v15231, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove77), (EN.Certificate.SharedKeys.v11783, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove91), (EN.Certificate.SharedKeys.v15441, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove98), (EN.Certificate.SharedKeys.v15448, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove78), (EN.Certificate.SharedKeys.v15691, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (10999) 67108864, #[(⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06804, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v16639, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove94), (EN.Certificate.SharedKeys.v17416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove2), (EN.Certificate.SharedKeys.v18784, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove34), (EN.Certificate.SharedKeys.v19841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v18784, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove50), (EN.Certificate.SharedKeys.v19841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove6), (EN.Certificate.SharedKeys.v23112, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove36), (EN.Certificate.SharedKeys.v23445, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v22388, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove58), (EN.Certificate.SharedKeys.v24428, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove95), (EN.Certificate.SharedKeys.v26373, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v26373, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove52), (EN.Certificate.SharedKeys.v27233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove96), (EN.Certificate.SharedKeys.v30708, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v25266, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove62), (EN.Certificate.SharedKeys.v25524, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v28834, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29562, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v28834, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove54), (EN.Certificate.SharedKeys.v29562, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31590, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31988, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32956, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34458, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34591, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-428967) 33554432, #[(⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06803, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v17249, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove1), (EN.Certificate.SharedKeys.v17416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove2), (EN.Certificate.SharedKeys.v19655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove3), (EN.Certificate.SharedKeys.v19841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v19655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove5), (EN.Certificate.SharedKeys.v19841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove6), (EN.Certificate.SharedKeys.v23364, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove7), (EN.Certificate.SharedKeys.v23445, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v24352, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove9), (EN.Certificate.SharedKeys.v24428, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove95), (EN.Certificate.SharedKeys.v27106, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v27106, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove13), (EN.Certificate.SharedKeys.v27233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove96), (EN.Certificate.SharedKeys.v31183, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v25447, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove17), (EN.Certificate.SharedKeys.v25524, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v29406, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29562, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v29406, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove21), (EN.Certificate.SharedKeys.v29562, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31927, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31988, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32898, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32956, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34519, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34591, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-126345) 16777216, #[(⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06802, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove97), (EN.Certificate.SharedKeys.v18505, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove33), (EN.Certificate.SharedKeys.v18784, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove34), (EN.Certificate.SharedKeys.v19655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove3), (EN.Certificate.SharedKeys.v19841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v22837, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove35), (EN.Certificate.SharedKeys.v23112, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove36), (EN.Certificate.SharedKeys.v23364, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove7), (EN.Certificate.SharedKeys.v23445, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v26152, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove37), (EN.Certificate.SharedKeys.v26373, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27106, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v30657, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove39), (EN.Certificate.SharedKeys.v30708, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31183, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v28702, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove41), (EN.Certificate.SharedKeys.v28834, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29406, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29562, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v31539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove43), (EN.Certificate.SharedKeys.v31590, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31927, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31988, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v33582, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v34420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34458, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34519, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34591, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-126345) 16777216, #[(⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-40291) 2097152, #[(⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06801, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v21950, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove57), (EN.Certificate.SharedKeys.v22388, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove58), (EN.Certificate.SharedKeys.v24352, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove9), (EN.Certificate.SharedKeys.v24428, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove95), (EN.Certificate.SharedKeys.v26152, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove37), (EN.Certificate.SharedKeys.v26373, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27106, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v26152, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove51), (EN.Certificate.SharedKeys.v26373, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove52), (EN.Certificate.SharedKeys.v27106, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove13), (EN.Certificate.SharedKeys.v27233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove96), (EN.Certificate.SharedKeys.v30657, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove39), (EN.Certificate.SharedKeys.v30708, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31183, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v32368, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove59), (EN.Certificate.SharedKeys.v32416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32898, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32956, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33582, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33582, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove55), (EN.Certificate.SharedKeys.v33660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34458, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34519, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34591, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06799 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2201345) 67108864, #[(⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06800, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v25082, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove61), (EN.Certificate.SharedKeys.v25266, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove62), (EN.Certificate.SharedKeys.v25447, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove17), (EN.Certificate.SharedKeys.v25524, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v28702, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove41), (EN.Certificate.SharedKeys.v28834, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29406, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29562, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v28702, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove53), (EN.Certificate.SharedKeys.v28834, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove54), (EN.Certificate.SharedKeys.v29406, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove21), (EN.Certificate.SharedKeys.v29562, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove43), (EN.Certificate.SharedKeys.v31590, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31927, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31988, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32368, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove59), (EN.Certificate.SharedKeys.v32416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32898, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32956, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33582, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33582, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove55), (EN.Certificate.SharedKeys.v33660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34458, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34519, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34591, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-795119) 67108864, #[(⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03272, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove63), (EN.Certificate.SharedKeys.v06810, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove64), (EN.Certificate.SharedKeys.v08136, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove65), (EN.Certificate.SharedKeys.v10662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove66), (EN.Certificate.SharedKeys.v11600, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove67), (EN.Certificate.SharedKeys.v10662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove68), (EN.Certificate.SharedKeys.v11600, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove69), (EN.Certificate.SharedKeys.v14030, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove70), (EN.Certificate.SharedKeys.v14393, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove71), (EN.Certificate.SharedKeys.v13029, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove72), (EN.Certificate.SharedKeys.v14535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove99), (EN.Certificate.SharedKeys.v14785, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove74), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v14785, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove76), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove77), (EN.Certificate.SharedKeys.v15424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove78), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-237759) 8388608, #[(⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03273, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove63), (EN.Certificate.SharedKeys.v06809, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v08136, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove65), (EN.Certificate.SharedKeys.v10660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove80), (EN.Certificate.SharedKeys.v11600, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove67), (EN.Certificate.SharedKeys.v10660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove81), (EN.Certificate.SharedKeys.v11600, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove69), (EN.Certificate.SharedKeys.v14029, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove82), (EN.Certificate.SharedKeys.v14393, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove71), (EN.Certificate.SharedKeys.v13027, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove83), (EN.Certificate.SharedKeys.v14535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove99), (EN.Certificate.SharedKeys.v14783, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove100), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v14783, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove101), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove77), (EN.Certificate.SharedKeys.v15423, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove98), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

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
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-508421) 67108864, #[(⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03271, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove87), (EN.Certificate.SharedKeys.v08396, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove88), (EN.Certificate.SharedKeys.v10660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove80), (EN.Certificate.SharedKeys.v10662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove66), (EN.Certificate.SharedKeys.v11600, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove67), (EN.Certificate.SharedKeys.v10973, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove89), (EN.Certificate.SharedKeys.v14029, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove82), (EN.Certificate.SharedKeys.v14030, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove70), (EN.Certificate.SharedKeys.v14393, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove71), (EN.Certificate.SharedKeys.v11078, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove90), (EN.Certificate.SharedKeys.v14783, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove100), (EN.Certificate.SharedKeys.v14785, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove74), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v11773, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove91), (EN.Certificate.SharedKeys.v15423, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove98), (EN.Certificate.SharedKeys.v15424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove78), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-508421) 67108864, #[(⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03269 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-779959) 67108864, #[(⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03270, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove63), (EN.Certificate.SharedKeys.v09144, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove92), (EN.Certificate.SharedKeys.v13027, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove83), (EN.Certificate.SharedKeys.v13029, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove72), (EN.Certificate.SharedKeys.v14535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove99), (EN.Certificate.SharedKeys.v11078, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove90), (EN.Certificate.SharedKeys.v14783, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove100), (EN.Certificate.SharedKeys.v14785, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove74), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove75), (EN.Certificate.SharedKeys.v11078, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove93), (EN.Certificate.SharedKeys.v14783, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove101), (EN.Certificate.SharedKeys.v14785, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove76), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove77), (EN.Certificate.SharedKeys.v11773, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove91), (EN.Certificate.SharedKeys.v15423, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove98), (EN.Certificate.SharedKeys.v15424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove78), (EN.Certificate.SharedKeys.v15697, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove79)]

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

end EN.Certificate.ReplayDegreeRows.Rows07888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-146003) 67108864, #[(⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06810, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v16640, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove94), (EN.Certificate.SharedKeys.v17417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove2), (EN.Certificate.SharedKeys.v18781, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove34), (EN.Certificate.SharedKeys.v19842, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v18781, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove50), (EN.Certificate.SharedKeys.v19842, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove6), (EN.Certificate.SharedKeys.v23114, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove36), (EN.Certificate.SharedKeys.v23446, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v22395, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove58), (EN.Certificate.SharedKeys.v24429, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove10), (EN.Certificate.SharedKeys.v26372, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v26372, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove52), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove96), (EN.Certificate.SharedKeys.v30709, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v25269, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove62), (EN.Certificate.SharedKeys.v25527, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v28840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29568, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v28840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove54), (EN.Certificate.SharedKeys.v29568, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31591, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31989, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32957, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34459, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34592, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1136559) 67108864, #[(⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06809, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v17253, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove102), (EN.Certificate.SharedKeys.v17417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove2), (EN.Certificate.SharedKeys.v19657, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove3), (EN.Certificate.SharedKeys.v19842, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v19657, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove5), (EN.Certificate.SharedKeys.v19842, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove6), (EN.Certificate.SharedKeys.v23366, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove7), (EN.Certificate.SharedKeys.v23446, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v24363, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove9), (EN.Certificate.SharedKeys.v24429, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove10), (EN.Certificate.SharedKeys.v27115, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v27115, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove13), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove96), (EN.Certificate.SharedKeys.v31184, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v25450, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove103), (EN.Certificate.SharedKeys.v25527, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v29412, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29568, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v29412, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove21), (EN.Certificate.SharedKeys.v29568, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31928, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31989, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32899, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32957, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34520, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34592, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (15739) 4194304, #[(⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06808, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove97), (EN.Certificate.SharedKeys.v18502, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove33), (EN.Certificate.SharedKeys.v18781, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove34), (EN.Certificate.SharedKeys.v19657, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove3), (EN.Certificate.SharedKeys.v19842, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove4), (EN.Certificate.SharedKeys.v22839, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove35), (EN.Certificate.SharedKeys.v23114, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove36), (EN.Certificate.SharedKeys.v23366, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove7), (EN.Certificate.SharedKeys.v23446, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove8), (EN.Certificate.SharedKeys.v26151, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove37), (EN.Certificate.SharedKeys.v26372, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27115, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v30658, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove39), (EN.Certificate.SharedKeys.v30709, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31184, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v28708, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove41), (EN.Certificate.SharedKeys.v28840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29412, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29568, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v31540, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove43), (EN.Certificate.SharedKeys.v31591, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31928, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31989, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v33583, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v34421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34459, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34520, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34592, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (15739) 4194304, #[(⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-49305) 4194304, #[(⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06807, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v21957, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove57), (EN.Certificate.SharedKeys.v22395, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove58), (EN.Certificate.SharedKeys.v24363, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove9), (EN.Certificate.SharedKeys.v24429, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove10), (EN.Certificate.SharedKeys.v26151, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove37), (EN.Certificate.SharedKeys.v26372, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove38), (EN.Certificate.SharedKeys.v27115, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove11), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove12), (EN.Certificate.SharedKeys.v26151, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove51), (EN.Certificate.SharedKeys.v26372, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove52), (EN.Certificate.SharedKeys.v27115, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove13), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove96), (EN.Certificate.SharedKeys.v30658, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove39), (EN.Certificate.SharedKeys.v30709, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove40), (EN.Certificate.SharedKeys.v31184, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove15), (EN.Certificate.SharedKeys.v31245, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove16), (EN.Certificate.SharedKeys.v32369, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove59), (EN.Certificate.SharedKeys.v32417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32899, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32957, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33583, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33583, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove55), (EN.Certificate.SharedKeys.v33661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34459, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34520, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34592, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06805 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (423965) 33554432, #[(⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06806, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove0), (EN.Certificate.SharedKeys.v25085, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove61), (EN.Certificate.SharedKeys.v25269, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove62), (EN.Certificate.SharedKeys.v25450, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove103), (EN.Certificate.SharedKeys.v25527, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove18), (EN.Certificate.SharedKeys.v28708, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove41), (EN.Certificate.SharedKeys.v28840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove42), (EN.Certificate.SharedKeys.v29412, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove19), (EN.Certificate.SharedKeys.v29568, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove20), (EN.Certificate.SharedKeys.v28708, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove53), (EN.Certificate.SharedKeys.v28840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove54), (EN.Certificate.SharedKeys.v29412, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove21), (EN.Certificate.SharedKeys.v29568, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove22), (EN.Certificate.SharedKeys.v31540, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove43), (EN.Certificate.SharedKeys.v31591, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove44), (EN.Certificate.SharedKeys.v31928, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove23), (EN.Certificate.SharedKeys.v31989, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove24), (EN.Certificate.SharedKeys.v32369, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove59), (EN.Certificate.SharedKeys.v32417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove60), (EN.Certificate.SharedKeys.v32899, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove25), (EN.Certificate.SharedKeys.v32957, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove26), (EN.Certificate.SharedKeys.v33583, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove45), (EN.Certificate.SharedKeys.v33661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove46), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove27), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove28), (EN.Certificate.SharedKeys.v33583, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove55), (EN.Certificate.SharedKeys.v33661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove56), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove29), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove30), (EN.Certificate.SharedKeys.v34421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove47), (EN.Certificate.SharedKeys.v34459, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove48), (EN.Certificate.SharedKeys.v34520, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove31), (EN.Certificate.SharedKeys.v34592, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-506299) 67108864, #[(⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03284, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06816, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove105), (EN.Certificate.SharedKeys.v08140, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10732, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11610, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10732, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11610, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14056, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14402, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14541, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove114), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-153119) 16777216, #[(⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03285, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06815, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v08140, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10731, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v11610, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10731, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v11610, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14055, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14402, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v14541, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove114), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-590311) 67108864, #[(⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03283, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove129), (EN.Certificate.SharedKeys.v09032, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove130), (EN.Certificate.SharedKeys.v10731, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v10732, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11610, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v13393, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove131), (EN.Certificate.SharedKeys.v14055, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14056, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14402, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v14028, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-590311) 67108864, #[(⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03281 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-703141) 67108864, #[(⟨5, 255, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03282, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v12087, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove134), (EN.Certificate.SharedKeys.v13192, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v13194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14541, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove114), (EN.Certificate.SharedKeys.v14028, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14028, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15263, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15513, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-35161) 2097152, #[(⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06816, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v16641, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove136), (EN.Certificate.SharedKeys.v17418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v18791, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v18791, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23118, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23448, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v22444, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24431, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25270, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25528, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29569, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29569, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31592, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31990, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32476, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v33027, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33753, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33753, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-272527) 16777216, #[(⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06815, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v17254, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove168), (EN.Certificate.SharedKeys.v17418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v19660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v19660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23370, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23448, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v24364, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24431, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25451, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25528, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v29413, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29569, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v29413, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29569, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31929, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31990, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32958, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33027, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v34195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34593, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-133613) 8388608, #[(⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06814, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove184), (EN.Certificate.SharedKeys.v18567, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove185), (EN.Certificate.SharedKeys.v18791, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v22843, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23118, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23370, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23448, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26227, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29413, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29569, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v31541, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31592, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31929, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31990, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33753, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34460, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34593, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-133613) 8388608, #[(⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-427227) 33554432, #[(⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06813, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v21997, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove193), (EN.Certificate.SharedKeys.v22444, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24364, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24431, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v26227, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26227, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27239, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31185, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v32418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32476, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32958, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33027, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33753, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33753, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34460, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34593, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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

end EN.Certificate.ReplayDegreeRows.Rows07904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06811 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1464573) 67108864, #[(⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06812, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v25086, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove197), (EN.Certificate.SharedKeys.v25270, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25451, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25528, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29413, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29569, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28709, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29413, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29569, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31541, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31592, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31929, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31990, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32476, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32958, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33027, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33753, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33753, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34460, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34593, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1784405) 67108864, #[(⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03306, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06823, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v08146, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10737, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v11616, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10744, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v11623, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14063, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14408, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13201, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v14547, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v14891, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14912, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-299975) 67108864, #[(⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03305, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove105), (EN.Certificate.SharedKeys.v08146, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10764, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11616, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10771, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11623, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14081, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14408, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13224, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14547, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14932, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-873861) 67108864, #[(⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v08940, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove130), (EN.Certificate.SharedKeys.v10737, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v10764, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11616, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v13400, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove131), (EN.Certificate.SharedKeys.v14063, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14081, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14408, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13878, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14891, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-368963) 67108864, #[(⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v09039, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove201), (EN.Certificate.SharedKeys.v10744, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v10771, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11623, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v13400, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove131), (EN.Certificate.SharedKeys.v14063, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14081, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14408, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v14035, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v14912, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v14932, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03301 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-288491) 67108864, #[(⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03302, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v12094, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove134), (EN.Certificate.SharedKeys.v13201, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v13224, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14547, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v13878, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14891, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15270, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14035, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v14912, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v14932, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15538, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (100851) 67108864, #[(⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06823, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v16642, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove136), (EN.Certificate.SharedKeys.v17419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v18792, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v18793, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23119, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23449, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v22445, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24432, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v26383, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26386, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25272, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25530, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28843, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29571, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29572, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31992, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32477, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v33028, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33754, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34301, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33755, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34302, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34533, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34644, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-669489) 67108864, #[(⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06822, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v17255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove168), (EN.Certificate.SharedKeys.v17419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v19661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v19662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23371, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23449, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v24366, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24432, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v27121, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25530, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v29414, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29571, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v29415, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29572, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31930, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31992, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32959, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33028, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v34196, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34301, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34197, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34302, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34644, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-717009) 33554432, #[(⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06821, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v18558, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove185), (EN.Certificate.SharedKeys.v18792, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v22844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23119, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23371, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23449, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26217, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26383, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28710, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28843, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29414, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29571, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v31542, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31930, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31992, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33663, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33754, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34196, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34301, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34461, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34533, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34644, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (440043) 67108864, #[(⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06820, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v18568, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove204), (EN.Certificate.SharedKeys.v18793, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v22844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23119, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23371, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23449, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26229, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26386, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27121, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28711, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29415, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29572, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31542, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31930, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31992, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33664, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33755, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34197, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34302, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34461, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34533, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34644, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-126801) 16777216, #[(⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06819, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v21998, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove193), (EN.Certificate.SharedKeys.v22445, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24366, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24432, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v26217, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26383, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27240, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26229, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26386, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27121, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31186, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v32419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32477, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32959, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33028, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33663, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33754, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34196, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34301, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33664, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33755, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34197, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34302, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34461, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34533, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34644, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06817 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1081683) 67108864, #[(⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06818, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v25088, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove197), (EN.Certificate.SharedKeys.v25272, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25530, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28710, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28843, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29414, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29571, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28711, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29415, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29572, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31542, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31930, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31992, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32477, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32959, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33028, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33663, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33754, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34196, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34301, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33664, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33755, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34197, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34302, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34461, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34533, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34644, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-432777) 33554432, #[(⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03322, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06829, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v08152, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10758, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v11629, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10758, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v11629, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14075, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14413, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13150, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v14547, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove114), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15721, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-189653) 67108864, #[(⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03321, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove105), (EN.Certificate.SharedKeys.v08152, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10778, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11629, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10778, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11629, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14087, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14413, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13211, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14547, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove114), (EN.Certificate.SharedKeys.v14925, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14925, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15544, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15721, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-28819) 4194304, #[(⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03320, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove129), (EN.Certificate.SharedKeys.v09046, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove130), (EN.Certificate.SharedKeys.v10758, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v10778, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11629, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v13406, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove131), (EN.Certificate.SharedKeys.v14075, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14087, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14413, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13989, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14925, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15439, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15544, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15721, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-28819) 4194304, #[(⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows07920
end
