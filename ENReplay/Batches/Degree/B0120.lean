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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07680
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1992643) 67108864, #[(⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03105, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (EN.Certificate.SharedKeys.v12880, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v13008, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14496, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v11118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14687, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11246, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14832, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14873, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v11789, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15486, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-53383) 33554432, #[(⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06661, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16616, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17391, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18736, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19802, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18746, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19810, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23076, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23421, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22365, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24412, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26316, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26346, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25246, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25489, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28786, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28796, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29514, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31550, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31939, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32379, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32910, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33596, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34117, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33607, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34429, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-792697) 67108864, #[(⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06660, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17236, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17391, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19605, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19802, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19615, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19810, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23328, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23421, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24412, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27073, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v31150, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25428, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25489, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29347, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29358, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29514, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31898, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31939, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32852, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32910, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34026, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34117, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34038, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34497, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2943) 67108864, #[(⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06659, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18467, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18736, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19605, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19802, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22809, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23076, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23328, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23421, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26106, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26316, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30631, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31150, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28654, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28786, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29347, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31550, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31898, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31939, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33596, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34026, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34117, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34391, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34429, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34497, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (85981) 4194304, #[(⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06658, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18476, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove74), (EN.Certificate.SharedKeys.v18746, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19615, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19810, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v22809, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23076, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23328, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23421, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26346, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27073, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30631, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31150, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28664, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28796, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29358, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29514, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31550, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31898, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31939, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33529, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33607, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34038, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34391, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34429, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34497, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-475329) 67108864, #[(⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06657, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21934, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22365, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24412, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26106, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26316, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26346, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27073, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30631, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31150, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32379, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32852, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32910, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33596, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34026, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34117, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33529, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33607, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34038, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34391, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34429, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34497, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-212087) 67108864, #[(⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06656, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25062, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25246, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25428, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25489, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28654, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28786, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29347, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28664, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28796, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29358, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29514, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31550, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31898, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31939, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32379, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32852, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32910, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33596, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34026, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34117, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33529, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33607, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34038, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34391, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34429, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34497, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1197329) 33554432, #[(⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06667, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08077, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10424, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11493, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10424, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11493, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13838, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14338, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12886, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14708, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14708, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15463, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1929175) 67108864, #[(⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03124, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06777, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (EN.Certificate.SharedKeys.v08077, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10646, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11493, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10646, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11493, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13976, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14338, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v13014, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14776, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14776, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove95), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15492, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1216633) 67108864, #[(⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03123, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove96), (EN.Certificate.SharedKeys.v08369, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10424, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10646, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11493, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v11018, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13838, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13976, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14338, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11159, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14708, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14776, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11801, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15463, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15492, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1216633) 67108864, #[(⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1764719) 67108864, #[(⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7101, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03122, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09170, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (EN.Certificate.SharedKeys.v12886, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v13014, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v11159, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14708, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14776, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11159, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14708, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14776, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove95), (EN.Certificate.SharedKeys.v15151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v11801, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15463, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15492, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1841029) 33554432, #[(⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06667, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17392, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18737, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19803, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18737, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19803, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23077, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23422, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22366, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24414, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26319, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26319, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30669, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25247, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25490, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28787, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28787, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31551, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31940, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32380, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32911, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33597, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33597, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34570, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1327709) 16777216, #[(⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06666, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17237, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17392, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19606, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19803, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19606, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19803, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23329, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23422, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24334, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24414, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v27054, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27054, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v31151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25429, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25490, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29348, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29348, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31899, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31940, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32853, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32911, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34027, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34027, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34498, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34570, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1340059) 67108864, #[(⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06665, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove100), (EN.Certificate.SharedKeys.v18468, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18737, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19606, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19803, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22810, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23077, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23329, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23422, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26108, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26319, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27054, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30632, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30669, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28655, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28787, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29348, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31517, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31551, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31899, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31940, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33597, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34027, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34392, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34498, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34570, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1340059) 67108864, #[(⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows07680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-8454095) 67108864, #[(⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06664, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21935, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22366, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24334, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24414, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26108, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26319, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27054, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26108, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26319, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27054, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30632, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30669, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31151, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32332, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32380, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32853, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32911, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33597, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34027, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33597, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34027, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34392, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34498, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34570, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1535287) 33554432, #[(⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06663, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25063, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25247, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25429, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25490, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28655, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28787, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29348, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28655, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28787, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29348, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31517, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31551, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31899, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31940, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32332, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32380, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32853, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32911, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33597, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34027, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33597, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34027, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34392, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34498, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34570, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2733685) 67108864, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03146, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06674, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08084, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10487, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11544, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13852, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14344, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12842, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v14694, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v15144, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14740, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v15208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-490569) 16777216, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03145, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06784, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (EN.Certificate.SharedKeys.v08084, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10653, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10716, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11544, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13983, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14344, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12976, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15144, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14866, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-673697) 16777216, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03144, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08376, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10653, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v11036, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13852, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13983, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14344, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14694, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15144, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11811, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1764239) 67108864, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03143, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08450, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove102), (EN.Certificate.SharedKeys.v10487, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v10716, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11544, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v11036, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13852, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13983, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14344, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11219, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14740, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14866, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v11811, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-425951) 33554432, #[(⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03142, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09114, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (EN.Certificate.SharedKeys.v12842, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v12976, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14694, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14762, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15144, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11219, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14740, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14866, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v11811, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15470, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1808081) 67108864, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06674, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17393, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18738, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19804, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18747, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19812, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23079, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23423, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22358, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24413, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26317, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26329, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27209, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25248, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25492, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28789, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28798, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31552, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31941, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32381, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32912, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33598, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34119, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33608, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34130, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34571, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-513543) 8388608, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06673, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17238, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17393, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19607, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19804, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19616, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19812, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23330, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23423, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24326, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24413, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27064, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27209, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25492, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29350, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29360, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31941, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32854, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32912, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34028, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34119, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34039, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34130, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34571, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-536353) 33554432, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06672, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18469, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18738, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19607, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19804, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22811, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23079, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23330, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23423, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26317, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30633, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28657, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28789, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29350, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31552, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31941, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33598, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34028, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34119, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34393, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34571, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2198803) 67108864, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06671, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18477, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove74), (EN.Certificate.SharedKeys.v18747, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19616, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19812, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v22811, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23079, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23330, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23423, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26117, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26329, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27064, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27209, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30633, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28666, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28798, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29360, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31552, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31941, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33530, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33608, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34039, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34130, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34393, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34571, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4910825) 67108864, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06670, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21928, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22358, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24326, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24413, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26317, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27053, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26117, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26329, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27064, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27209, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30633, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30670, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31152, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32381, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32854, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32912, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33598, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34028, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34119, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33530, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33608, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34039, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34130, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34393, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34571, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-418415) 8388608, #[(⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06669, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25064, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25248, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25492, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28657, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28789, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29350, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28666, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28798, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29360, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31552, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31941, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32381, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32854, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32912, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33598, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34028, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34119, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33530, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33608, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34039, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34130, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34393, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34571, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (25587) 33554432, #[(⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16619, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17394, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18740, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19805, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18749, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23080, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23424, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22368, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24415, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26320, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26347, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25239, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25491, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28788, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28797, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31553, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31942, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32382, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32913, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33599, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34120, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33609, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34432, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34572, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (48529) 8388608, #[(⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06680, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17239, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17394, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19608, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19805, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23331, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23424, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24335, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24415, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27074, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v31153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25491, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29349, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29359, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31942, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32855, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32913, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34029, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34120, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34040, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34500, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34572, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2122559) 67108864, #[(⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06679, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18470, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18740, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19608, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19805, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22812, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23080, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23331, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23424, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26109, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26320, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30634, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28656, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28788, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29349, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31553, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31942, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33521, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33599, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34029, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34120, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34394, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34432, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34500, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34572, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (110265) 33554432, #[(⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06678, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18478, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove74), (EN.Certificate.SharedKeys.v18749, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v22812, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23080, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23331, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23424, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26126, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26347, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27074, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30634, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28665, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28797, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29359, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31553, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31942, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33531, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33609, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34040, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34394, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34432, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34500, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34572, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (340925) 67108864, #[(⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06677, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21936, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22368, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24335, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24415, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26109, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26320, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26126, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26347, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27074, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30634, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31153, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32334, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32382, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32855, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32913, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33521, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33599, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34029, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34120, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33531, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33609, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34040, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34394, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34432, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34500, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34572, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1005767) 33554432, #[(⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06676, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25056, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25239, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25491, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28656, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28788, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29349, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28665, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28797, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29359, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31553, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31942, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32334, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32382, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32855, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32913, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33521, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33599, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34029, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34120, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33531, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33609, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34040, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34394, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34432, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34500, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34572, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-703763) 67108864, #[(⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03161, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06688, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (EN.Certificate.SharedKeys.v08089, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10445, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10522, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11550, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13859, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14349, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12914, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14693, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14850, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-735973) 67108864, #[(⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03162, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06687, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08089, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10443, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11550, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13858, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14349, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12912, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14691, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v15157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14848, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-250379) 16777216, #[(⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03160, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08348, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10443, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10445, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v11004, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13858, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13859, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14349, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11124, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14691, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v14693, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1162339) 67108864, #[(⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03159, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08456, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove102), (EN.Certificate.SharedKeys.v10520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v10522, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11550, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v11004, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13858, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13859, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14349, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11252, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14848, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14850, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-911167) 67108864, #[(⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03158, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09163, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (EN.Certificate.SharedKeys.v12912, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v12914, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v11124, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14691, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v14693, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11252, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14848, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14850, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15465, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15656, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (578619) 33554432, #[(⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06688, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16620, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17395, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18741, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18753, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19815, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23081, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23425, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22371, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24416, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26321, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27201, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26352, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25249, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25494, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28790, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28800, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31557, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31947, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32385, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32917, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33603, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33614, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34137, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34437, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34573, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3234329) 67108864, #[(⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06687, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17240, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17395, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19609, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19619, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19815, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23332, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23425, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24337, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24416, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v27056, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27201, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27078, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25433, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25494, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29352, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29363, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31902, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31947, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32859, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32917, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34034, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34046, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34137, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34573, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-12667) 16777216, #[(⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06686, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18471, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18741, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19609, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23081, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23332, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23425, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26110, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26321, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27056, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27201, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28658, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28790, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29352, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31557, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31902, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31947, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33603, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34034, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34399, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34437, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34573, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-865857) 67108864, #[(⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06685, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18482, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove74), (EN.Certificate.SharedKeys.v18753, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19619, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19815, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v22813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23081, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23332, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23425, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26352, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27078, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28800, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29363, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31557, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31902, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31947, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33614, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34046, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34137, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34399, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34437, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34573, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-768355) 67108864, #[(⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06684, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21939, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22371, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24337, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24416, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26110, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26321, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27056, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27201, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26131, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26352, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27078, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31155, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32337, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32385, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32859, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32917, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33603, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34034, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33614, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34046, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34137, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34399, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34437, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34573, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-906791) 33554432, #[(⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06683, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25065, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25249, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25433, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25494, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28658, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28790, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29352, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28800, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29363, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31557, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31902, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31947, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32337, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32385, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32859, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32917, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33603, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34034, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34125, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33614, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34046, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34137, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34399, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34437, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34573, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2048155) 67108864, #[(⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03174, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06695, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove106), (EN.Certificate.SharedKeys.v08093, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11510, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10466, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove107), (EN.Certificate.SharedKeys.v13866, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove108), (EN.Certificate.SharedKeys.v14354, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12921, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove109), (EN.Certificate.SharedKeys.v14519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14750, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15174, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14719, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove110), (EN.Certificate.SharedKeys.v15477, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove111), (EN.Certificate.SharedKeys.v15661, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1751693) 67108864, #[(⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06694, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08093, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10464, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11510, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove107), (EN.Certificate.SharedKeys.v13865, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14354, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12919, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14717, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v15174, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14748, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove112), (EN.Certificate.SharedKeys.v15175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove110), (EN.Certificate.SharedKeys.v15475, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15661, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1666473) 33554432, #[(⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03172, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08383, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove113), (EN.Certificate.SharedKeys.v10499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v10466, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove107), (EN.Certificate.SharedKeys.v11023, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13865, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13866, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove108), (EN.Certificate.SharedKeys.v14354, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11166, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove114), (EN.Certificate.SharedKeys.v14748, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove112), (EN.Certificate.SharedKeys.v14719, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove110), (EN.Certificate.SharedKeys.v11806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15475, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15477, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove111), (EN.Certificate.SharedKeys.v15661, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-675269) 67108864, #[(⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03173, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08382, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10464, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10501, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11510, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v11023, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13865, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13866, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove108), (EN.Certificate.SharedKeys.v14354, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11165, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14717, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14750, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15174, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15475, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15477, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove111), (EN.Certificate.SharedKeys.v15661, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1081987) 67108864, #[(⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1788, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03171, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (EN.Certificate.SharedKeys.v12919, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v12921, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove109), (EN.Certificate.SharedKeys.v14519, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v11165, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14717, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14750, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15174, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11166, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove114), (EN.Certificate.SharedKeys.v14748, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove112), (EN.Certificate.SharedKeys.v14719, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15175, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove110), (EN.Certificate.SharedKeys.v11806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15475, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15477, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove111), (EN.Certificate.SharedKeys.v15661, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-671573) 33554432, #[(⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06695, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16621, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17396, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18744, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19807, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18750, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19814, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23082, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23426, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22372, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24418, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26325, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27204, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26348, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27212, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30676, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31204, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25250, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25495, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28791, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28799, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31558, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31948, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32386, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32918, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33604, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34126, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33613, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34136, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34438, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34574, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1915791) 67108864, #[(⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06694, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17241, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17396, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19610, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19807, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19814, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23426, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24338, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24418, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v27059, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27204, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27075, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27212, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v31156, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31204, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25434, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25495, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29353, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29362, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31903, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31948, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32860, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32918, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34035, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34126, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34045, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34136, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34502, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34574, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-142095) 67108864, #[(⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06693, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18474, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18744, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19610, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19807, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22814, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23082, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23426, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26114, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26325, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27059, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27204, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30636, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30676, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31156, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31204, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28659, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28791, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29353, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31558, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31903, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31948, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33526, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33604, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34035, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34126, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34400, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34438, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34502, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34574, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (64895) 8388608, #[(⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06692, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18479, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove74), (EN.Certificate.SharedKeys.v18750, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19814, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v22814, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23082, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23426, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26348, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27075, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27212, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30636, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30676, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31156, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31204, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28667, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28799, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29362, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31558, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31903, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31948, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33535, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33613, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34045, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34136, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34400, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34438, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34502, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34574, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5910105) 67108864, #[(⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06691, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21940, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22372, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24338, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24418, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26114, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26325, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27059, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27204, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26348, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27075, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27212, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30636, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30676, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31156, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31204, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32338, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32386, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32860, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32918, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33526, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33604, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34035, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34126, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33535, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33613, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34045, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34136, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34400, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34438, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34502, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34574, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1054735) 33554432, #[(⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06690, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25066, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25250, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25434, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25495, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28659, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28791, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29353, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28667, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28799, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29362, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29518, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31558, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31903, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31948, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32338, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32386, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32860, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32918, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33526, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33604, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34035, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34126, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33535, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33613, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34045, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34136, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34400, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34438, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34502, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34574, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1849247) 33554432, #[(⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03196, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06702, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08100, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10473, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11517, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10529, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11562, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13873, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14360, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove115), (EN.Certificate.SharedKeys.v14712, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v15168, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14843, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v15218, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove110), (EN.Certificate.SharedKeys.v15484, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-709447) 33554432, #[(⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03195, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06727, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (EN.Certificate.SharedKeys.v08100, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10548, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11517, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11562, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13944, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14360, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12865, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove115), (EN.Certificate.SharedKeys.v14743, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15168, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14770, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15218, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove110), (EN.Certificate.SharedKeys.v15497, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-633345) 8388608, #[(⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03194, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08390, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10473, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10548, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11517, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v11043, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13873, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13944, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14360, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11145, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14712, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v14743, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15168, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11818, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15484, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15497, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1592919) 67108864, #[(⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03193, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08463, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove102), (EN.Certificate.SharedKeys.v10529, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v10569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11562, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v11043, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13873, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13944, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14360, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11225, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove114), (EN.Certificate.SharedKeys.v14843, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14770, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15218, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove110), (EN.Certificate.SharedKeys.v11818, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15484, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15497, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-171627) 4194304, #[(⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03192, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09120, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove116), (EN.Certificate.SharedKeys.v12900, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v12865, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove115), (EN.Certificate.SharedKeys.v11145, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14712, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v14743, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15168, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11225, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove114), (EN.Certificate.SharedKeys.v14843, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14770, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15218, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove110), (EN.Certificate.SharedKeys.v11818, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15484, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15497, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15668, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6037) 1048576, #[(⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06702, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16622, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17397, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18745, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19808, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18754, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19817, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23083, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23427, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22369, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24417, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26324, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26351, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30677, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31205, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25251, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25496, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28792, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29510, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28801, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31559, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31949, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32387, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32919, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33605, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33615, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34138, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34439, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34575, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2364013) 33554432, #[(⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06701, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17242, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17397, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19612, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19808, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19621, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19817, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23335, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23427, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24336, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24417, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v27058, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27077, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v31157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31205, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25435, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25496, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29354, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29510, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29364, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31904, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31949, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32861, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32919, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34036, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34047, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34138, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34575, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07728
end
