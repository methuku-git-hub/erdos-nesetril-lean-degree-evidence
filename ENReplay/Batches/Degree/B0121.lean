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
namespace EN.Certificate.ReplayDegreeRows.Rows07744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-178409) 16777216, #[(⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06700, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18475, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18745, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19612, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19808, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22815, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23083, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23335, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23427, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26113, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26324, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27058, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30637, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30677, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31205, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28660, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28792, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29354, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29510, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31521, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31559, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31904, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31949, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33527, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33605, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34036, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34401, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34439, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34575, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-789031) 67108864, #[(⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06699, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18483, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove74), (EN.Certificate.SharedKeys.v18754, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19621, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19817, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v22815, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23083, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23335, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23427, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26130, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26351, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27077, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30637, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30677, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31205, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28669, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28801, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29364, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31521, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31559, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31904, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31949, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33615, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34047, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34138, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34401, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34439, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34575, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1906287) 67108864, #[(⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06698, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21937, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22369, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24336, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24417, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26113, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26324, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27058, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26130, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26351, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27077, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30637, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30677, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31157, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31205, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32339, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32387, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32861, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32919, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33527, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33605, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34036, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33615, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34047, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34138, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34401, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34439, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34575, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2173259) 67108864, #[(⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06697, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25067, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25251, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25435, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25496, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28660, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28792, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29354, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29510, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28669, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28801, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29364, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29520, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31521, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31559, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31904, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31949, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32339, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32387, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32861, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32919, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33527, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33605, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34036, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34127, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33615, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34047, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34138, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34401, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34439, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34575, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-89141) 33554432, #[(⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03217, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06709, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08106, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10452, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11524, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13880, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14367, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12928, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14700, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v15189, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14799, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove112), (EN.Certificate.SharedKeys.v15239, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v15430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15675, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-27981) 33554432, #[(⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03216, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06791, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (EN.Certificate.SharedKeys.v08106, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10632, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11524, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10674, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13990, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14367, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v13021, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14730, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15189, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14822, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove95), (EN.Certificate.SharedKeys.v15239, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v15435, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15675, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (44779) 33554432, #[(⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03215, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08355, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10452, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10632, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11524, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10979, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13880, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13990, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14367, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11085, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14700, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v14730, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15189, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11778, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15435, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15675, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (10707) 16777216, #[(⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08409, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove102), (EN.Certificate.SharedKeys.v10508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v10674, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11569, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v10979, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13880, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13990, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14367, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11111, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14799, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove112), (EN.Certificate.SharedKeys.v14822, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove95), (EN.Certificate.SharedKeys.v15239, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v11778, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15435, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15675, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03212 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-705867) 33554432, #[(⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09150, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (EN.Certificate.SharedKeys.v12928, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v13021, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v11085, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14700, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v14730, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15189, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11111, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14799, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove112), (EN.Certificate.SharedKeys.v14822, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove95), (EN.Certificate.SharedKeys.v15239, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v11778, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15435, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15675, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1345817) 67108864, #[(⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06709, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16623, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17398, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18742, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19809, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18751, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19818, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23084, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23428, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22373, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24419, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26323, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27206, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26350, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27217, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30678, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31206, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25253, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25498, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28795, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29513, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28804, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29523, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31560, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31950, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32388, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32920, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33606, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34128, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33616, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34139, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34440, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34576, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-263457) 67108864, #[(⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06708, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17244, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17398, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19613, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19809, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19622, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19818, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23336, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23428, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24341, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24419, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v27061, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27206, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27080, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27217, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v31158, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31206, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25437, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25498, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29357, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29513, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29367, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29523, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31905, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31950, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32862, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32920, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34037, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34128, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34048, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34139, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34576, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-11487) 33554432, #[(⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06707, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18472, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18742, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19613, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19809, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22816, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23084, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23336, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23428, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26112, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26323, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27061, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27206, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30638, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30678, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31158, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31206, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28663, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28795, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29357, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29513, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31522, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31560, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31905, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31950, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33528, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33606, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34037, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34128, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34402, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34440, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34576, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1083677) 67108864, #[(⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06706, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18480, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove74), (EN.Certificate.SharedKeys.v18751, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19622, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19818, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v22816, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23084, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23336, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23428, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26350, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27080, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27217, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30638, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30678, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31158, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31206, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28672, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28804, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29367, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29523, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31522, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31560, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31905, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31950, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33538, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33616, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34048, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34139, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34402, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34440, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34576, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-232583) 33554432, #[(⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06705, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21941, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22373, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24341, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24419, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove27), (EN.Certificate.SharedKeys.v26112, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26323, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27061, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27206, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26129, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26350, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27080, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27217, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove31), (EN.Certificate.SharedKeys.v30638, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30678, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31158, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31206, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32340, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32388, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32862, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32920, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33528, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33606, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34037, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34128, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33538, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33616, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34048, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34139, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34402, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34440, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34576, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06703 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1150529) 67108864, #[(⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06704, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25069, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25253, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25437, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25498, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28663, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28795, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29357, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29513, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28672, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28804, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29367, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29523, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31522, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31560, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31905, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31950, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32340, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32388, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32862, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32920, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33528, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33606, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34037, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34128, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33538, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33616, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34048, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34139, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34402, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34440, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34504, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34576, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-139797) 16777216, #[(⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03233, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06715, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08112, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11582, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11582, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13938, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14378, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12835, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14496, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v14726, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14726, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15490, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows07744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-326325) 8388608, #[(⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03232, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06797, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (EN.Certificate.SharedKeys.v08112, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10723, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11582, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10723, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11582, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v14010, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14378, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12963, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14496, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove95), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15507, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-955575) 67108864, #[(⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03231, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove96), (EN.Certificate.SharedKeys.v08470, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10723, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11582, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v11068, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13938, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14010, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14378, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14726, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11824, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15490, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15507, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-955575) 67108864, #[(⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03229 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4066955) 67108864, #[(⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7101, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03230, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09091, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (EN.Certificate.SharedKeys.v12835, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v12963, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14496, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v11199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14726, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11199, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14726, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove95), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v11824, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15490, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15507, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-635651) 33554432, #[(⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06715, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17399, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18755, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19820, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18755, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19820, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23094, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22357, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24412, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26327, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26327, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30679, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31207, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25254, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29533, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29533, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31561, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31951, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32389, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32921, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34441, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34577, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4390051) 67108864, #[(⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06714, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17245, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17399, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19820, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19820, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23339, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24325, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24412, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v31159, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31207, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25444, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29377, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29533, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29377, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29533, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31906, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31951, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32863, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32921, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34049, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34049, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34577, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-312657) 8388608, #[(⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06713, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove100), (EN.Certificate.SharedKeys.v18484, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18755, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19820, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22819, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23094, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23339, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23430, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26116, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26327, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30639, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30679, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31159, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31207, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29377, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29533, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31523, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31561, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31906, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31951, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33539, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34049, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34403, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34441, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34577, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-312657) 8388608, #[(⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3205309) 67108864, #[(⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06712, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21927, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22357, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24325, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24412, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26116, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26327, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26116, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26327, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27063, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30639, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30679, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31159, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31207, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32341, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32389, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32863, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32921, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33539, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34049, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33539, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34049, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34403, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34441, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34577, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06710 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2833413) 67108864, #[(⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06711, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25070, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25254, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25444, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29377, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29533, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28813, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29377, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29533, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31523, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31561, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31906, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31951, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32341, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32389, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32863, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32921, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33539, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34049, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33539, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33617, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34049, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34140, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34403, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34441, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34577, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-516045) 67108864, #[(⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06721, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16625, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17401, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18757, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19821, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18757, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19821, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23095, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22360, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24415, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26330, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26330, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30680, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25241, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25500, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31562, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31952, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32390, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32922, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34442, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34578, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (164999) 67108864, #[(⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06720, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17246, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17401, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19625, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19821, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19625, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19821, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23340, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24327, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24415, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v31160, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25439, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25500, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29369, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29369, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31907, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31952, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32864, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32922, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34050, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34050, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34578, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1131313) 67108864, #[(⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06719, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove100), (EN.Certificate.SharedKeys.v18485, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18757, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19625, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19821, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22820, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23095, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23340, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23431, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26330, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30640, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30680, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31160, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28674, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29369, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31524, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31562, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31907, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31952, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34050, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34404, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34442, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34578, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (1131313) 67108864, #[(⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-27771) 16777216, #[(⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06718, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21929, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22360, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24327, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24415, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26330, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26118, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26330, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27065, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30640, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30680, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31160, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31208, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32342, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32390, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32864, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32922, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34050, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34050, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34404, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34442, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34578, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06716 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-588651) 33554432, #[(⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06717, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25057, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25241, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25439, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25500, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28674, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29369, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28674, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28806, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29369, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29525, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31524, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove71), (EN.Certificate.SharedKeys.v31562, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31907, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove61), (EN.Certificate.SharedKeys.v31952, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32342, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32390, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32864, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32922, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34050, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33618, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34050, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34141, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34404, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34442, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34506, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34578, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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

end EN.Certificate.ReplayDegreeRows.Rows07760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2509307) 67108864, #[(⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03190, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06728, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (EN.Certificate.SharedKeys.v08099, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10550, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10571, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11561, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13945, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14359, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12867, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14744, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15167, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14772, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15218, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v15499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15667, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1120341) 67108864, #[(⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03195, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06701, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08099, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10471, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10527, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11561, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13872, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14359, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12898, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v14711, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v15167, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14841, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v15218, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v15482, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15667, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-942067) 33554432, #[(⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03189, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08389, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10471, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10550, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11516, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v11042, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13872, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13945, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14359, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11144, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14711, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v14744, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15167, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11817, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15482, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15667, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-378997) 8388608, #[(⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03188, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v08462, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove102), (EN.Certificate.SharedKeys.v10527, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v10571, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11561, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v11042, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13872, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13945, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14359, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11226, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove114), (EN.Certificate.SharedKeys.v14841, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14772, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15218, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v11817, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15482, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15667, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03186 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5312735) 67108864, #[(⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03187, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09121, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove116), (EN.Certificate.SharedKeys.v12898, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v12867, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14515, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove4), (EN.Certificate.SharedKeys.v11144, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14711, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove6), (EN.Certificate.SharedKeys.v14744, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15167, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11226, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove114), (EN.Certificate.SharedKeys.v14841, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14772, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15218, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove12), (EN.Certificate.SharedKeys.v11817, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15482, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15499, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15667, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-45761) 67108864, #[(⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06728, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16626, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17402, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18758, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19822, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18761, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19823, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23096, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23432, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22363, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24417, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26331, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27211, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26335, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30683, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31212, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25255, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28814, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29535, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28815, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31565, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31956, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32393, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32926, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33622, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34146, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33623, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34147, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34445, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34579, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-608169) 16777216, #[(⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06727, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17242, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove117), (EN.Certificate.SharedKeys.v17402, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19626, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19822, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19627, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19823, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23341, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23432, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24329, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24417, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v27066, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27211, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27069, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v31162, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31212, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25435, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove118), (EN.Certificate.SharedKeys.v25508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29379, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29535, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29380, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31911, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31956, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32868, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32926, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34055, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34146, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34056, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34147, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34507, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34579, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (137203) 16777216, #[(⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06726, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18486, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18758, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19626, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19822, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22821, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23096, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23341, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23432, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26119, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26331, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27066, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27211, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30641, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30683, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31162, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31212, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28682, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28814, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29379, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29535, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31527, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31565, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31911, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31956, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33544, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33622, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34055, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34146, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34407, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34445, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34507, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34579, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-138993) 16777216, #[(⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06725, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v18489, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove74), (EN.Certificate.SharedKeys.v18761, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19627, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19823, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v22821, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23096, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23341, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23432, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26123, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26335, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27069, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30641, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30683, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31162, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31212, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28683, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28815, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29380, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31527, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31565, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31911, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31956, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33545, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33623, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34056, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34147, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34407, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34445, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34507, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34579, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (35233) 4194304, #[(⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06724, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21932, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22363, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24329, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24417, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26119, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26331, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27066, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27211, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26123, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26335, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27069, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30641, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30683, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31162, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31212, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32345, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32393, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32868, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32926, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33544, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33622, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34055, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34146, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33545, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33623, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34056, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34147, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34407, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34445, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34507, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34579, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06722 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (12765) 16777216, #[(⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06723, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25071, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25255, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25435, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove118), (EN.Certificate.SharedKeys.v25508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28682, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28814, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29379, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29535, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28683, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28815, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29380, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29536, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31527, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31565, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31911, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31956, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32345, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32393, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32868, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32926, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33544, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33622, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34055, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34146, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33545, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33623, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34056, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34147, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34407, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34445, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34507, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34579, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2736503) 67108864, #[(⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03244, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06734, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (EN.Certificate.SharedKeys.v08122, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10578, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11587, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10578, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11587, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13951, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14382, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12854, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v14765, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove119), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14765, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove120), (EN.Certificate.SharedKeys.v15686, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1527285) 33554432, #[(⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03245, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06733, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08122, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10576, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11587, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10576, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11587, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13950, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14382, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12852, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v14763, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14763, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15686, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-900331) 33554432, #[(⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03243, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove96), (EN.Certificate.SharedKeys.v08476, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10576, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10578, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11587, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v11073, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13950, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v13951, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14382, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11205, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14763, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14765, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove119), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11829, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove120), (EN.Certificate.SharedKeys.v15686, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-900331) 33554432, #[(⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03241 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-166011) 67108864, #[(⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03242, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09096, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (EN.Certificate.SharedKeys.v12852, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v12854, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v11205, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14763, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14765, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove119), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11205, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14763, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14765, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove11), (EN.Certificate.SharedKeys.v15214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v11829, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15503, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove90), (EN.Certificate.SharedKeys.v15505, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove120), (EN.Certificate.SharedKeys.v15686, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows07776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1991181) 33554432, #[(⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06734, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16627, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17403, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18762, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19824, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18762, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19824, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23097, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23433, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22361, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24416, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26334, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26334, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30684, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25256, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28816, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28816, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31566, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31957, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32394, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32927, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34446, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34580, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-814661) 33554432, #[(⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06733, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17247, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17403, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19629, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19824, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19629, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19824, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23343, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23433, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24328, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24416, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v27068, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27068, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v31163, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25445, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29381, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29381, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31912, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31957, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32869, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32927, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34057, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34057, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34580, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (262109) 33554432, #[(⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06732, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove100), (EN.Certificate.SharedKeys.v18490, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18762, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19629, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19824, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22822, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23097, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23343, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23433, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26122, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26334, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27068, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30642, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30684, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31163, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28816, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29381, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31528, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31566, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31912, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31957, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33546, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34057, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34408, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34446, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34580, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (262109) 33554432, #[(⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-106957) 16777216, #[(⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06731, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21930, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22361, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24328, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24416, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26122, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26334, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27068, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26122, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26334, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27068, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30642, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30684, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31163, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31213, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32346, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32394, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32869, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32927, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33546, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34057, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33546, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34057, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34408, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34446, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34580, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06729 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1421939) 67108864, #[(⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42414, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06730, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v25072, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove80), (EN.Certificate.SharedKeys.v25256, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25445, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28816, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29381, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove76), (EN.Certificate.SharedKeys.v28816, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29381, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29537, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31528, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31566, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31912, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31957, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32346, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32394, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32869, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32927, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33546, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34057, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33546, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33624, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34057, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34148, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34408, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34446, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34508, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34580, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3452763) 67108864, #[(⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03261, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06740, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v08132, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10557, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v11594, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10557, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove84), (EN.Certificate.SharedKeys.v11594, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v13957, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14388, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12873, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v14531, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v14758, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v15232, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14758, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v15232, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15443, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15692, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-436165) 16777216, #[(⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03260, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v06803, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove91), (EN.Certificate.SharedKeys.v08132, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove81), (EN.Certificate.SharedKeys.v10681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11594, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove93), (EN.Certificate.SharedKeys.v11594, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove85), (EN.Certificate.SharedKeys.v14016, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14388, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v12982, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14531, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v14808, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15232, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v14808, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove95), (EN.Certificate.SharedKeys.v15232, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v15447, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15692, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-194225) 16777216, #[(⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03259, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove96), (EN.Certificate.SharedKeys.v08416, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove97), (EN.Certificate.SharedKeys.v10557, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove82), (EN.Certificate.SharedKeys.v10681, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove92), (EN.Certificate.SharedKeys.v11594, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove83), (EN.Certificate.SharedKeys.v10992, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove98), (EN.Certificate.SharedKeys.v13957, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove86), (EN.Certificate.SharedKeys.v14016, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove94), (EN.Certificate.SharedKeys.v14388, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove87), (EN.Certificate.SharedKeys.v11098, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14758, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14808, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15232, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11784, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15443, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15447, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15692, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-194225) 16777216, #[(⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03257 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-819865) 16777216, #[(⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7101, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7101, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7166, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03258, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove0), (EN.Certificate.SharedKeys.v09108, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove1), (EN.Certificate.SharedKeys.v12873, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove2), (EN.Certificate.SharedKeys.v12982, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove3), (EN.Certificate.SharedKeys.v14531, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove101), (EN.Certificate.SharedKeys.v11098, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove5), (EN.Certificate.SharedKeys.v14758, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove88), (EN.Certificate.SharedKeys.v14808, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove7), (EN.Certificate.SharedKeys.v15232, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove8), (EN.Certificate.SharedKeys.v11098, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove9), (EN.Certificate.SharedKeys.v14758, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove10), (EN.Certificate.SharedKeys.v14808, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove95), (EN.Certificate.SharedKeys.v15232, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove89), (EN.Certificate.SharedKeys.v11784, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove13), (EN.Certificate.SharedKeys.v15443, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove14), (EN.Certificate.SharedKeys.v15447, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove15), (EN.Certificate.SharedKeys.v15692, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove16)]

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
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-341963) 16777216, #[(⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06740, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v16628, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove18), (EN.Certificate.SharedKeys.v17405, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v18759, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19825, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v18759, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove22), (EN.Certificate.SharedKeys.v19825, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23098, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23434, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v22364, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24420, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27216, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27216, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30685, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25258, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove34), (EN.Certificate.SharedKeys.v25511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v28819, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v28819, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove38), (EN.Certificate.SharedKeys.v29540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31567, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31958, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32395, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32928, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33625, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34149, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33625, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34149, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34447, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34581, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (355285) 33554432, #[(⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48124, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06739, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v17249, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove50), (EN.Certificate.SharedKeys.v17405, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove19), (EN.Certificate.SharedKeys.v19630, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19825, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v19630, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove52), (EN.Certificate.SharedKeys.v19825, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove23), (EN.Certificate.SharedKeys.v23344, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23434, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v24332, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24420, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v27071, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27216, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v27071, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27216, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v31164, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v25447, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove58), (EN.Certificate.SharedKeys.v25511, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove35), (EN.Certificate.SharedKeys.v29384, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v29384, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove60), (EN.Certificate.SharedKeys.v29540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove39), (EN.Certificate.SharedKeys.v31913, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31958, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v32870, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32928, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v34058, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34149, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34058, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34149, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34581, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-97855) 8388608, #[(⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06738, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove100), (EN.Certificate.SharedKeys.v18487, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove66), (EN.Certificate.SharedKeys.v18759, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove20), (EN.Certificate.SharedKeys.v19630, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove51), (EN.Certificate.SharedKeys.v19825, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove21), (EN.Certificate.SharedKeys.v22823, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove67), (EN.Certificate.SharedKeys.v23098, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove24), (EN.Certificate.SharedKeys.v23344, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove53), (EN.Certificate.SharedKeys.v23434, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove25), (EN.Certificate.SharedKeys.v26121, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27071, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27216, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v30643, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30685, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31164, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v28687, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove70), (EN.Certificate.SharedKeys.v28819, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove36), (EN.Certificate.SharedKeys.v29384, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove59), (EN.Certificate.SharedKeys.v29540, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove37), (EN.Certificate.SharedKeys.v31529, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove105), (EN.Certificate.SharedKeys.v31567, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove40), (EN.Certificate.SharedKeys.v31913, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove104), (EN.Certificate.SharedKeys.v31958, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove41), (EN.Certificate.SharedKeys.v33547, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33625, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34058, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34149, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v34409, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34447, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34581, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-97855) 8388608, #[(⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06735 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-23855) 2097152, #[(⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39533, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44026, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06737, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove17), (EN.Certificate.SharedKeys.v21933, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove78), (EN.Certificate.SharedKeys.v22364, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove26), (EN.Certificate.SharedKeys.v24332, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove54), (EN.Certificate.SharedKeys.v24420, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove103), (EN.Certificate.SharedKeys.v26121, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove68), (EN.Certificate.SharedKeys.v26333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove28), (EN.Certificate.SharedKeys.v27071, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove55), (EN.Certificate.SharedKeys.v27216, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove29), (EN.Certificate.SharedKeys.v26121, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove75), (EN.Certificate.SharedKeys.v26333, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove30), (EN.Certificate.SharedKeys.v27071, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove56), (EN.Certificate.SharedKeys.v27216, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove99), (EN.Certificate.SharedKeys.v30643, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove69), (EN.Certificate.SharedKeys.v30685, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove32), (EN.Certificate.SharedKeys.v31164, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove57), (EN.Certificate.SharedKeys.v31214, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove33), (EN.Certificate.SharedKeys.v32347, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove79), (EN.Certificate.SharedKeys.v32395, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove42), (EN.Certificate.SharedKeys.v32870, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove62), (EN.Certificate.SharedKeys.v32928, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove43), (EN.Certificate.SharedKeys.v33547, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove72), (EN.Certificate.SharedKeys.v33625, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove44), (EN.Certificate.SharedKeys.v34058, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove63), (EN.Certificate.SharedKeys.v34149, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove45), (EN.Certificate.SharedKeys.v33547, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove77), (EN.Certificate.SharedKeys.v33625, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove46), (EN.Certificate.SharedKeys.v34058, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove64), (EN.Certificate.SharedKeys.v34149, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove47), (EN.Certificate.SharedKeys.v34409, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove73), (EN.Certificate.SharedKeys.v34447, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove48), (EN.Certificate.SharedKeys.v34509, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove65), (EN.Certificate.SharedKeys.v34581, EN.Certificate.ReplayDegreeMaskMoves.Rows07680.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07792
end
