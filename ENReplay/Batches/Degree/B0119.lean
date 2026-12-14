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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07488
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763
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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P022

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-624911) 67108864, #[(⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06618, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16986, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove99), (EN.Certificate.SharedKeys.v17384, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v19496, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19716, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v19584, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19789, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23315, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23410, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v24262, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24406, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v26708, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26973, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v27036, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27175, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v24958, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25416, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27898, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29066, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v29182, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29326, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31826, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31889, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32768, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32846, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33871, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33926, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33968, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34019, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34280, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-36233) 4194304, #[(⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06617, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18429, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove1), (EN.Certificate.SharedKeys.v18703, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove115), (EN.Certificate.SharedKeys.v19496, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19716, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v22794, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23061, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23315, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23410, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v25835, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25954, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26708, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26973, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v27736, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove17), (EN.Certificate.SharedKeys.v28418, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27898, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29066, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v31452, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31507, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31826, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31889, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33221, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33299, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33871, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33926, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v34098, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34280, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-105303) 16777216, #[(⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06616, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18542, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove33), (EN.Certificate.SharedKeys.v18776, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19584, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19789, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v22794, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23061, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23315, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23410, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v26195, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26361, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27036, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27175, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v28512, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28633, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29182, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29326, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31452, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31507, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31826, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31889, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33430, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33508, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33968, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34019, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34098, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34280, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (11503) 4194304, #[(⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06615, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v21900, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove49), (EN.Certificate.SharedKeys.v22323, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24262, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24406, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25835, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25954, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26708, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26973, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26195, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26361, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27036, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27175, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v32259, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32325, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32768, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32846, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33221, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33299, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33871, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33926, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33430, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33508, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33968, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34019, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34098, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34280, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (11583) 2097152, #[(⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06614, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v24728, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove57), (EN.Certificate.SharedKeys.v25228, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v24958, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25416, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27736, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove17), (EN.Certificate.SharedKeys.v28418, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27898, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29066, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28512, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28633, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29182, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29326, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31452, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31507, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31826, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31889, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32259, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32325, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32768, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32846, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33221, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33299, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33871, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33926, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33430, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33508, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33968, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34019, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34098, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34280, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34385, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-536039) 16777216, #[(⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02952, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v06626, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove62), (EN.Certificate.SharedKeys.v07960, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10257, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove102), (EN.Certificate.SharedKeys.v10835, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v12682, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove66), (EN.Certificate.SharedKeys.v13250, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13733, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v10641, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11318, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v13734, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14181, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14739, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (EN.Certificate.SharedKeys.v14972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove109), (EN.Certificate.SharedKeys.v15206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15368, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-334617) 33554432, #[(⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02956, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v05750, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove78), (EN.Certificate.SharedKeys.v07959, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v07960, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10835, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10073, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove106), (EN.Certificate.SharedKeys.v11316, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v13250, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v14180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v10074, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v13251, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v11318, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v14181, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14607, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove108), (EN.Certificate.SharedKeys.v14969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove109), (EN.Certificate.SharedKeys.v15368, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2354857) 67108864, #[(⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02953, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove114), (EN.Certificate.SharedKeys.v06624, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove86), (EN.Certificate.SharedKeys.v07959, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v10257, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove102), (EN.Certificate.SharedKeys.v10835, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10638, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11316, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v13733, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v12683, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove88), (EN.Certificate.SharedKeys.v13251, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v13734, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14181, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14736, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v14969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v15206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15368, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1825189) 67108864, #[(⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02950, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08695, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove90), (EN.Certificate.SharedKeys.v10074, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v12683, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove88), (EN.Certificate.SharedKeys.v13251, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v10641, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11318, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v13734, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14181, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v13481, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove91), (EN.Certificate.SharedKeys.v14607, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove108), (EN.Certificate.SharedKeys.v14736, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v14969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14739, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (EN.Certificate.SharedKeys.v14972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove109), (EN.Certificate.SharedKeys.v15206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15368, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-168615) 67108864, #[(⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02951, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08694, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove92), (EN.Certificate.SharedKeys.v10073, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove106), (EN.Certificate.SharedKeys.v10638, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11316, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v12682, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove66), (EN.Certificate.SharedKeys.v13250, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13733, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v13481, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove91), (EN.Certificate.SharedKeys.v14607, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove108), (EN.Certificate.SharedKeys.v14736, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v14969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14739, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (EN.Certificate.SharedKeys.v14972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove109), (EN.Certificate.SharedKeys.v15206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15368, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1708195) 67108864, #[(⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06626, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16611, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove93), (EN.Certificate.SharedKeys.v17385, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v18704, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove115), (EN.Certificate.SharedKeys.v19717, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v18778, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19791, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23062, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23411, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v22314, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24403, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25950, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26362, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27177, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30623, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v25229, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v25417, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v28419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v29067, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28635, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29328, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31508, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31890, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32326, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32847, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33300, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33927, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33510, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v34021, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34190, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (422501) 67108864, #[(⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06625, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16987, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove99), (EN.Certificate.SharedKeys.v17385, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v19498, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19717, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v19587, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19791, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23317, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23411, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v24258, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24403, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v26704, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v27038, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27177, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v31075, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v24959, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25417, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27899, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29067, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v29184, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29328, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31827, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31890, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32769, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32847, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33872, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33927, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33970, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34021, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34281, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-721857) 33554432, #[(⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06624, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18430, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove1), (EN.Certificate.SharedKeys.v18704, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove115), (EN.Certificate.SharedKeys.v19498, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19717, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v22795, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23062, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23317, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23411, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v25833, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25950, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26704, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v30565, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30623, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31075, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v27737, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove17), (EN.Certificate.SharedKeys.v28419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27899, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29067, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v31453, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31508, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31827, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31890, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33222, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33300, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33872, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33927, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v34099, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34190, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34281, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-170121) 8388608, #[(⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06623, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18546, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove33), (EN.Certificate.SharedKeys.v18778, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19587, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19791, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v22795, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23062, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23317, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23411, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v26198, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26362, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27038, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27177, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30565, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30623, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31075, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v28514, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28635, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29184, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29328, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31453, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31508, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31827, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31890, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33432, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33510, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33970, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34021, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34099, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34190, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34281, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (595473) 67108864, #[(⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06622, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v21891, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove49), (EN.Certificate.SharedKeys.v22314, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24258, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24403, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25833, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25950, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26704, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26198, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26362, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27038, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27177, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30565, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30623, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31075, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v32260, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32326, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32769, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32847, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33222, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33300, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33872, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33927, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33432, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33510, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33970, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34021, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34099, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34190, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34281, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (550689) 67108864, #[(⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06621, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v24729, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove57), (EN.Certificate.SharedKeys.v25229, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v24959, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25417, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27737, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove17), (EN.Certificate.SharedKeys.v28419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27899, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29067, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28514, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28635, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29184, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29328, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31453, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31508, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31827, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31890, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32260, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32326, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32769, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32847, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33222, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33300, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33872, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33927, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33432, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33510, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33970, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34021, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34099, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34190, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34281, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34386, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-685135) 33554432, #[(⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03014, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v06633, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove86), (EN.Certificate.SharedKeys.v07979, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v10275, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove102), (EN.Certificate.SharedKeys.v10870, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10648, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11338, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove81), (EN.Certificate.SharedKeys.v13760, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove69), (EN.Certificate.SharedKeys.v12721, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove88), (EN.Certificate.SharedKeys.v13303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v13779, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14225, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove125), (EN.Certificate.SharedKeys.v14778, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v15014, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v15237, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-101575) 16777216, #[(⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03019, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v05778, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove78), (EN.Certificate.SharedKeys.v07979, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v08005, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10870, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10088, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove106), (EN.Certificate.SharedKeys.v11338, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove81), (EN.Certificate.SharedKeys.v13272, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v14207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove69), (EN.Certificate.SharedKeys.v10174, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v13303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v11410, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove126), (EN.Certificate.SharedKeys.v14225, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove125), (EN.Certificate.SharedKeys.v14618, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove108), (EN.Certificate.SharedKeys.v15014, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v15035, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove109), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1137231) 67108864, #[(⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03013, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v06540, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove62), (EN.Certificate.SharedKeys.v08005, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10275, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove102), (EN.Certificate.SharedKeys.v10870, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v12617, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove110), (EN.Certificate.SharedKeys.v13272, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13760, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove69), (EN.Certificate.SharedKeys.v10603, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11410, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove126), (EN.Certificate.SharedKeys.v13779, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14225, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove125), (EN.Certificate.SharedKeys.v14795, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove111), (EN.Certificate.SharedKeys.v15035, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove109), (EN.Certificate.SharedKeys.v15237, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1147539) 67108864, #[(⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03012, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08667, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove92), (EN.Certificate.SharedKeys.v10088, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove106), (EN.Certificate.SharedKeys.v10648, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11338, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove81), (EN.Certificate.SharedKeys.v12617, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove110), (EN.Certificate.SharedKeys.v13272, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13760, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove69), (EN.Certificate.SharedKeys.v13468, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove91), (EN.Certificate.SharedKeys.v14618, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove108), (EN.Certificate.SharedKeys.v14778, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v15014, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14795, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove111), (EN.Certificate.SharedKeys.v15035, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove109), (EN.Certificate.SharedKeys.v15237, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-498813) 16777216, #[(⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03011, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08883, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove90), (EN.Certificate.SharedKeys.v10174, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v12721, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove88), (EN.Certificate.SharedKeys.v13303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v10603, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11410, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove126), (EN.Certificate.SharedKeys.v13779, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14225, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove125), (EN.Certificate.SharedKeys.v13468, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove91), (EN.Certificate.SharedKeys.v14618, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove108), (EN.Certificate.SharedKeys.v14778, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v15014, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14795, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove111), (EN.Certificate.SharedKeys.v15035, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove109), (EN.Certificate.SharedKeys.v15237, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-282631) 8388608, #[(⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06633, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16612, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove93), (EN.Certificate.SharedKeys.v17386, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v18705, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove115), (EN.Certificate.SharedKeys.v19719, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v18779, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19792, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23063, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23413, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v22324, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24407, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25955, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26975, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26365, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30626, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v25231, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v25420, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v28422, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v29071, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28638, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29331, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31511, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31893, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32327, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32848, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33301, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33928, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33511, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v34022, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34191, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-501629) 67108864, #[(⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06632, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16992, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove99), (EN.Certificate.SharedKeys.v17386, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v19499, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19719, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v19588, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19792, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23318, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23413, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v24265, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24407, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v26710, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26975, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v27041, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v31079, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v24963, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25420, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27904, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29071, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v29187, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29331, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31831, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31893, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32770, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32848, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33873, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33928, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33971, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34022, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34282, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-648931) 16777216, #[(⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06631, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18424, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove100), (EN.Certificate.SharedKeys.v18705, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove115), (EN.Certificate.SharedKeys.v19499, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19719, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v22796, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23063, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23318, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23413, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v25830, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25955, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26710, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26975, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v30569, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30626, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31079, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v27742, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove17), (EN.Certificate.SharedKeys.v28422, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27904, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29071, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v31457, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31511, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31831, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31893, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33223, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33301, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33873, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33928, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v34100, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34191, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34282, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-131091) 8388608, #[(⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06630, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18543, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove33), (EN.Certificate.SharedKeys.v18779, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19588, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19792, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v22796, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23063, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23318, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23413, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v26197, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26365, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27041, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30569, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30626, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31079, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v28517, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28638, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29187, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29331, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31457, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31511, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31831, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31893, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33433, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33511, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33971, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34022, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34100, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34191, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34282, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-230123) 67108864, #[(⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06629, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v21901, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove49), (EN.Certificate.SharedKeys.v22324, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24265, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24407, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25830, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25955, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26710, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26975, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26197, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26365, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27041, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27180, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30569, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30626, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31079, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v32261, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32327, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32770, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32848, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33223, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33301, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33873, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33928, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33433, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33511, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33971, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34022, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34100, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34191, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34282, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-370739) 67108864, #[(⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06628, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v24734, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove57), (EN.Certificate.SharedKeys.v25231, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v24963, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25420, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27742, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove17), (EN.Certificate.SharedKeys.v28422, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27904, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29071, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28517, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28638, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29187, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29331, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31457, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31511, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31831, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31893, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32261, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32327, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32770, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32848, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33223, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33301, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33873, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33928, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33433, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33511, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33971, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34022, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34100, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34191, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34282, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34387, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-82403) 33554432, #[(⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02933, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v06640, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove62), (EN.Certificate.SharedKeys.v07986, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10251, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove102), (EN.Certificate.SharedKeys.v10829, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v12675, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove66), (EN.Certificate.SharedKeys.v13237, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13726, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14174, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v10690, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11399, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v13774, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14213, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14831, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (EN.Certificate.SharedKeys.v15019, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15362, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-197093) 67108864, #[(⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02942, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v05744, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove78), (EN.Certificate.SharedKeys.v07952, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v07986, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10829, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10054, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove106), (EN.Certificate.SharedKeys.v11303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v13237, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v14174, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v10142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v13292, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v11399, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v14213, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14601, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove124), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v15019, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15362, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-710579) 67108864, #[(⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02937, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v06617, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove86), (EN.Certificate.SharedKeys.v07952, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v10251, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove102), (EN.Certificate.SharedKeys.v10829, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10624, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v13726, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14174, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v12715, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove88), (EN.Certificate.SharedKeys.v13292, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v13774, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14213, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14722, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15362, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-37159) 4194304, #[(⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02931, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08870, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove90), (EN.Certificate.SharedKeys.v10142, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v12715, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove88), (EN.Certificate.SharedKeys.v13292, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v10690, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11399, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v13774, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14213, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v13460, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove91), (EN.Certificate.SharedKeys.v14601, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove124), (EN.Certificate.SharedKeys.v14722, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14831, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (EN.Certificate.SharedKeys.v15019, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15362, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-227013) 33554432, #[(⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02932, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08659, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove92), (EN.Certificate.SharedKeys.v10054, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove106), (EN.Certificate.SharedKeys.v10624, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v12675, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove66), (EN.Certificate.SharedKeys.v13237, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13726, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14174, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v13460, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove91), (EN.Certificate.SharedKeys.v14601, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove124), (EN.Certificate.SharedKeys.v14722, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14831, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (EN.Certificate.SharedKeys.v15019, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15200, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15362, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-628647) 67108864, #[(⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06640, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16613, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove93), (EN.Certificate.SharedKeys.v17387, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v18707, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove115), (EN.Certificate.SharedKeys.v19720, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v18785, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19798, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23066, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23414, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v22311, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24401, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25949, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26968, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26367, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27186, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31146, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v25232, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v25422, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v28423, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v29073, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28644, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29337, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31512, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31894, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32328, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32849, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33302, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33929, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33515, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v34023, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-853219) 67108864, #[(⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06639, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16993, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove99), (EN.Certificate.SharedKeys.v17387, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v19501, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19720, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v19599, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19798, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23321, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23414, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v24256, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24401, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v26703, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26968, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v27043, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27186, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31146, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v24965, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25422, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27906, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29073, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v29193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29337, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31894, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32771, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32849, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33874, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33929, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34023, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-630655) 33554432, #[(⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06638, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18429, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove100), (EN.Certificate.SharedKeys.v18707, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove115), (EN.Certificate.SharedKeys.v19501, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19720, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v22799, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23066, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23321, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23414, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v25832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25949, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26703, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26968, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v30570, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31146, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v27736, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove101), (EN.Certificate.SharedKeys.v28423, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27906, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29073, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v31458, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31512, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31894, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33224, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33302, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33874, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33929, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-104531) 4194304, #[(⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06637, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18556, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove33), (EN.Certificate.SharedKeys.v18785, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19599, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19798, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v22799, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23066, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23321, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23414, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v26210, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26367, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27043, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27186, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30570, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31146, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v28523, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28644, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29337, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31458, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31512, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31894, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33437, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33515, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34023, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-720597) 67108864, #[(⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06636, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v21888, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove49), (EN.Certificate.SharedKeys.v22311, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24256, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24401, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25949, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26703, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26968, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26210, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26367, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27043, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27186, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30570, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30627, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31146, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v32262, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32328, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32771, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32849, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33224, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33302, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33874, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33929, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33437, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33515, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34023, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-645781) 33554432, #[(⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06635, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v24735, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove57), (EN.Certificate.SharedKeys.v25232, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v24965, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25422, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27736, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove101), (EN.Certificate.SharedKeys.v28423, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27906, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29073, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28523, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28644, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29337, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31458, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31512, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31894, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32262, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32328, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32771, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32849, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33224, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33302, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33874, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33929, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33437, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33515, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34023, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34101, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34192, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34283, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34388, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3881073) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02988, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v06647, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove62), (EN.Certificate.SharedKeys.v08020, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10268, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove102), (EN.Certificate.SharedKeys.v10855, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v12693, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove66), (EN.Certificate.SharedKeys.v13264, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13745, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v10697, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v13793, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14239, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14856, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (EN.Certificate.SharedKeys.v15043, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15229, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15391, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-261731) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02997, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v05770, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove78), (EN.Certificate.SharedKeys.v07972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v08020, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10855, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10108, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove106), (EN.Certificate.SharedKeys.v11329, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v13264, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v14193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v10154, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v13311, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v11419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v14239, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14623, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove124), (EN.Certificate.SharedKeys.v14990, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v15043, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15391, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-652971) 33554432, #[(⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02992, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v06533, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove86), (EN.Certificate.SharedKeys.v07972, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v10268, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove102), (EN.Certificate.SharedKeys.v10855, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10589, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11329, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v13745, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v12635, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove104), (EN.Certificate.SharedKeys.v13311, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v13793, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14239, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14754, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v14990, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v15229, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15391, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-318385) 16777216, #[(⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02986, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08744, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove90), (EN.Certificate.SharedKeys.v10154, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v12635, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove104), (EN.Certificate.SharedKeys.v13311, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v10697, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v13793, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove72), (EN.Certificate.SharedKeys.v14239, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v13486, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove91), (EN.Certificate.SharedKeys.v14623, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove124), (EN.Certificate.SharedKeys.v14754, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v14990, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14856, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (EN.Certificate.SharedKeys.v15043, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15229, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15391, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (378077) 67108864, #[(⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02987, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08708, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove92), (EN.Certificate.SharedKeys.v10108, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove106), (EN.Certificate.SharedKeys.v10589, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11329, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v12693, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove66), (EN.Certificate.SharedKeys.v13264, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13745, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove103), (EN.Certificate.SharedKeys.v14193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v13486, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove91), (EN.Certificate.SharedKeys.v14623, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove124), (EN.Certificate.SharedKeys.v14754, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove105), (EN.Certificate.SharedKeys.v14990, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14856, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove74), (EN.Certificate.SharedKeys.v15043, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15229, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15391, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-23459) 1048576, #[(⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06647, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16614, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove93), (EN.Certificate.SharedKeys.v17389, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v18706, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove2), (EN.Certificate.SharedKeys.v19722, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v18786, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19799, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23067, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23416, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v22315, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24404, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25952, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26971, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26370, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30629, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31148, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v25234, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v25424, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v28426, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v29076, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28647, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29340, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31514, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31896, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32329, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32850, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33930, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33516, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v34024, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1611499) 67108864, #[(⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06646, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16998, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove99), (EN.Certificate.SharedKeys.v17389, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v19502, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19722, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v19600, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19799, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23322, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23416, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v24261, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24404, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v26706, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26971, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v27046, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v31084, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31148, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v24969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25424, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27911, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29076, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v29196, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29340, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31836, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31896, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32772, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32850, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33875, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33930, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33973, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34024, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (367167) 33554432, #[(⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06645, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18423, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove100), (EN.Certificate.SharedKeys.v18706, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove2), (EN.Certificate.SharedKeys.v19502, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19722, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v22800, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23067, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23322, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23416, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v25829, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25952, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26706, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26971, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v30574, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30629, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31084, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31148, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v27740, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove101), (EN.Certificate.SharedKeys.v28426, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27911, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29076, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v31462, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31514, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31836, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31896, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33225, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33875, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33930, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (31343) 16777216, #[(⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06644, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18550, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove33), (EN.Certificate.SharedKeys.v18786, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19600, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19799, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v22800, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23067, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23322, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23416, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v26207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26370, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27046, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30574, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30629, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31084, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31148, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v28526, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28647, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29196, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29340, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31462, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31514, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31836, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31896, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33438, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33516, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33973, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34024, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1165389) 67108864, #[(⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06643, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v21892, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove49), (EN.Certificate.SharedKeys.v22315, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24261, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove51), (EN.Certificate.SharedKeys.v24404, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25829, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25952, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove116), (EN.Certificate.SharedKeys.v26706, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26971, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26370, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27046, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27189, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30574, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30629, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31084, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31148, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v32263, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32329, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32772, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32850, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33225, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33875, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33930, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33438, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33516, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33973, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34024, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2167179) 67108864, #[(⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06642, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v24740, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove57), (EN.Certificate.SharedKeys.v25234, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v24969, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25424, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27740, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove101), (EN.Certificate.SharedKeys.v28426, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27911, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29076, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28526, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28647, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29196, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29340, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31462, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31514, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31836, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31896, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32263, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32329, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32772, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32850, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33225, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33303, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33875, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33930, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33438, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33516, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33973, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34024, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34102, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34193, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34284, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34389, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-32453) 4194304, #[(⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03064, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v06654, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove62), (EN.Certificate.SharedKeys.v08065, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10252, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove112), (EN.Certificate.SharedKeys.v10921, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v12739, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove66), (EN.Certificate.SharedKeys.v13347, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13773, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove68), (EN.Certificate.SharedKeys.v14285, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v10711, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11473, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v13808, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove113), (EN.Certificate.SharedKeys.v14319, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14875, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove111), (EN.Certificate.SharedKeys.v15124, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15253, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15415, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-243863) 16777216, #[(⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03073, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v05813, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove78), (EN.Certificate.SharedKeys.v08045, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v08065, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove63), (EN.Certificate.SharedKeys.v10921, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove80), (EN.Certificate.SharedKeys.v11457, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v13347, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v14285, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v10182, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v13368, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v11473, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v14319, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14635, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove84), (EN.Certificate.SharedKeys.v15104, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v15124, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15415, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-567867) 33554432, #[(⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03068, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v06512, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove86), (EN.Certificate.SharedKeys.v08045, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove79), (EN.Certificate.SharedKeys.v10252, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove112), (EN.Certificate.SharedKeys.v10921, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove65), (EN.Certificate.SharedKeys.v10582, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11457, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v13773, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove68), (EN.Certificate.SharedKeys.v14285, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v12589, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove104), (EN.Certificate.SharedKeys.v13368, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v13808, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove113), (EN.Certificate.SharedKeys.v14319, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v14781, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove89), (EN.Certificate.SharedKeys.v15104, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v15253, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15415, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-735027) 67108864, #[(⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03062, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08716, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove90), (EN.Certificate.SharedKeys.v10182, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove107), (EN.Certificate.SharedKeys.v12589, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove104), (EN.Certificate.SharedKeys.v13368, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove83), (EN.Certificate.SharedKeys.v10711, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove70), (EN.Certificate.SharedKeys.v11473, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove71), (EN.Certificate.SharedKeys.v13808, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove113), (EN.Certificate.SharedKeys.v14319, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove73), (EN.Certificate.SharedKeys.v13522, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove123), (EN.Certificate.SharedKeys.v14635, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove84), (EN.Certificate.SharedKeys.v14781, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove89), (EN.Certificate.SharedKeys.v15104, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14875, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove111), (EN.Certificate.SharedKeys.v15124, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15253, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15415, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1519133) 67108864, #[(⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03063, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove61), (EN.Certificate.SharedKeys.v08904, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove92), (EN.Certificate.SharedKeys.v10207, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove80), (EN.Certificate.SharedKeys.v10582, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove87), (EN.Certificate.SharedKeys.v11457, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove120), (EN.Certificate.SharedKeys.v12739, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove66), (EN.Certificate.SharedKeys.v13347, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove67), (EN.Certificate.SharedKeys.v13773, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove68), (EN.Certificate.SharedKeys.v14285, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove119), (EN.Certificate.SharedKeys.v13522, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove123), (EN.Certificate.SharedKeys.v14635, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove84), (EN.Certificate.SharedKeys.v14781, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove89), (EN.Certificate.SharedKeys.v15104, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove85), (EN.Certificate.SharedKeys.v14875, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove111), (EN.Certificate.SharedKeys.v15124, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove75), (EN.Certificate.SharedKeys.v15253, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove76), (EN.Certificate.SharedKeys.v15415, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove77)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-436529) 67108864, #[(⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06654, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v16615, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove93), (EN.Certificate.SharedKeys.v17390, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v18703, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove2), (EN.Certificate.SharedKeys.v19725, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v18788, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19800, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23070, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v22325, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24409, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25954, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove10), (EN.Certificate.SharedKeys.v26980, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26379, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27195, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30630, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31149, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v25237, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v25426, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v28432, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v29080, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28653, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29346, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31515, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31897, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33304, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33931, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33517, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v34025, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-305303) 16777216, #[(⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06653, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v17013, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove99), (EN.Certificate.SharedKeys.v17390, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove94), (EN.Certificate.SharedKeys.v19503, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19725, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v19602, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19800, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v23324, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v24266, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove117), (EN.Certificate.SharedKeys.v24409, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v26715, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26980, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v27050, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27195, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v31094, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31149, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v24983, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25426, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27931, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29080, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v29202, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29346, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31846, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31897, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33931, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33974, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34025, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-16047) 2097152, #[(⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06652, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove100), (EN.Certificate.SharedKeys.v18703, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove2), (EN.Certificate.SharedKeys.v19503, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove3), (EN.Certificate.SharedKeys.v19725, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove4), (EN.Certificate.SharedKeys.v22803, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23070, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23324, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v25828, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25954, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove10), (EN.Certificate.SharedKeys.v26715, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26980, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v30584, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30630, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31094, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31149, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v27753, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove101), (EN.Certificate.SharedKeys.v28432, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27931, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29080, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v31472, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31515, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31846, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31897, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33304, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33931, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-996645) 67108864, #[(⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06651, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v18547, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove33), (EN.Certificate.SharedKeys.v18788, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove34), (EN.Certificate.SharedKeys.v19602, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove35), (EN.Certificate.SharedKeys.v19800, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove36), (EN.Certificate.SharedKeys.v22803, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove5), (EN.Certificate.SharedKeys.v23070, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove6), (EN.Certificate.SharedKeys.v23324, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove7), (EN.Certificate.SharedKeys.v23419, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove8), (EN.Certificate.SharedKeys.v26206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26379, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27050, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27195, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30584, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30630, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31094, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31149, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v28532, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28653, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29202, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29346, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31472, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31515, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31846, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31897, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v33439, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33517, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33974, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34025, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2029779) 33554432, #[(⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06650, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v21902, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove49), (EN.Certificate.SharedKeys.v22325, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove50), (EN.Certificate.SharedKeys.v24266, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove117), (EN.Certificate.SharedKeys.v24409, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove52), (EN.Certificate.SharedKeys.v25828, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove9), (EN.Certificate.SharedKeys.v25954, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove10), (EN.Certificate.SharedKeys.v26715, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove11), (EN.Certificate.SharedKeys.v26980, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove12), (EN.Certificate.SharedKeys.v26206, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove37), (EN.Certificate.SharedKeys.v26379, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove38), (EN.Certificate.SharedKeys.v27050, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove39), (EN.Certificate.SharedKeys.v27195, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove40), (EN.Certificate.SharedKeys.v30584, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove13), (EN.Certificate.SharedKeys.v30630, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove14), (EN.Certificate.SharedKeys.v31094, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove15), (EN.Certificate.SharedKeys.v31149, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove16), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33304, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33931, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33439, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33517, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33974, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34025, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-298461) 16777216, #[(⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06649, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove0), (EN.Certificate.SharedKeys.v24755, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove57), (EN.Certificate.SharedKeys.v25237, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove58), (EN.Certificate.SharedKeys.v24983, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove59), (EN.Certificate.SharedKeys.v25426, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove95), (EN.Certificate.SharedKeys.v27753, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove101), (EN.Certificate.SharedKeys.v28432, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove18), (EN.Certificate.SharedKeys.v27931, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove19), (EN.Certificate.SharedKeys.v29080, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove96), (EN.Certificate.SharedKeys.v28532, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove41), (EN.Certificate.SharedKeys.v28653, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove42), (EN.Certificate.SharedKeys.v29202, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove43), (EN.Certificate.SharedKeys.v29346, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove44), (EN.Certificate.SharedKeys.v31472, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove21), (EN.Certificate.SharedKeys.v31515, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove22), (EN.Certificate.SharedKeys.v31846, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove23), (EN.Certificate.SharedKeys.v31897, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove24), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove53), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove54), (EN.Certificate.SharedKeys.v32773, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove55), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove56), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove25), (EN.Certificate.SharedKeys.v33304, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove26), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove27), (EN.Certificate.SharedKeys.v33931, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove28), (EN.Certificate.SharedKeys.v33439, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove45), (EN.Certificate.SharedKeys.v33517, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove46), (EN.Certificate.SharedKeys.v33974, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove47), (EN.Certificate.SharedKeys.v34025, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove48), (EN.Certificate.SharedKeys.v34103, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove29), (EN.Certificate.SharedKeys.v34194, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove30), (EN.Certificate.SharedKeys.v34285, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove31), (EN.Certificate.SharedKeys.v34390, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-606389) 33554432, #[(⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03109, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove127), (EN.Certificate.SharedKeys.v06661, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove128), (EN.Certificate.SharedKeys.v08072, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove129), (EN.Certificate.SharedKeys.v10417, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove130), (EN.Certificate.SharedKeys.v11486, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove131), (EN.Certificate.SharedKeys.v10480, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove132), (EN.Certificate.SharedKeys.v11531, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove133), (EN.Certificate.SharedKeys.v13832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove134), (EN.Certificate.SharedKeys.v14332, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove135), (EN.Certificate.SharedKeys.v12880, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove136), (EN.Certificate.SharedKeys.v14496, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove137), (EN.Certificate.SharedKeys.v14687, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove138), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove139), (EN.Certificate.SharedKeys.v14832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove140), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove141), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove142), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove143)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-252259) 33554432, #[(⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03108, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove127), (EN.Certificate.SharedKeys.v06771, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove144), (EN.Certificate.SharedKeys.v08072, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove129), (EN.Certificate.SharedKeys.v10625, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove145), (EN.Certificate.SharedKeys.v11486, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove131), (EN.Certificate.SharedKeys.v10709, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove146), (EN.Certificate.SharedKeys.v11531, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove133), (EN.Certificate.SharedKeys.v13970, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove147), (EN.Certificate.SharedKeys.v14332, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove135), (EN.Certificate.SharedKeys.v13008, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove148), (EN.Certificate.SharedKeys.v14496, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove137), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove149), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove139), (EN.Certificate.SharedKeys.v14873, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove150), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove141), (EN.Certificate.SharedKeys.v15486, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove151), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove143)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1135965) 33554432, #[(⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03107, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove127), (EN.Certificate.SharedKeys.v08342, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove152), (EN.Certificate.SharedKeys.v10417, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove130), (EN.Certificate.SharedKeys.v10625, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove145), (EN.Certificate.SharedKeys.v11486, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove131), (EN.Certificate.SharedKeys.v10998, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove153), (EN.Certificate.SharedKeys.v13832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove134), (EN.Certificate.SharedKeys.v13970, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove147), (EN.Certificate.SharedKeys.v14332, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove135), (EN.Certificate.SharedKeys.v11118, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove154), (EN.Certificate.SharedKeys.v14687, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove138), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove149), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove139), (EN.Certificate.SharedKeys.v11789, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove155), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove142), (EN.Certificate.SharedKeys.v15486, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove151), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove143)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-190639) 16777216, #[(⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03106, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove127), (EN.Certificate.SharedKeys.v08443, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove156), (EN.Certificate.SharedKeys.v10480, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove132), (EN.Certificate.SharedKeys.v10709, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove146), (EN.Certificate.SharedKeys.v11531, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove133), (EN.Certificate.SharedKeys.v10998, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove153), (EN.Certificate.SharedKeys.v13832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove134), (EN.Certificate.SharedKeys.v13970, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove147), (EN.Certificate.SharedKeys.v14332, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove135), (EN.Certificate.SharedKeys.v11246, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove157), (EN.Certificate.SharedKeys.v14832, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove140), (EN.Certificate.SharedKeys.v14873, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove150), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove141), (EN.Certificate.SharedKeys.v11789, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove155), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove142), (EN.Certificate.SharedKeys.v15486, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove151), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows07488.maskMove143)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07664
end
