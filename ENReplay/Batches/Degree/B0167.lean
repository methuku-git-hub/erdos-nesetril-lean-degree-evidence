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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10560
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P022
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P056

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3948765) 33554432, #[(⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08878, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18183, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20087, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20989, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24831, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28229, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30817, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26575, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27042, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v30926, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31078, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34875, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36853, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37913, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37974, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27670, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32304, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33271, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35020, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38210, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37171, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38785, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v39027, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39118, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39340, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39431, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39691, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4225957) 33554432, #[(⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08877, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18528, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19649, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20087, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20989, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26449, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26888, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28229, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30817, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26760, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27109, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30926, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31078, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36802, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36899, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37913, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37974, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28493, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32667, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33271, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37171, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38785, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38910, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38953, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39027, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39118, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39509, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39600, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39691, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3352769) 33554432, #[(⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08876, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21880, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24831, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26449, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26888, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28229, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30817, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28156, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30566, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34875, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36853, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36802, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36899, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37913, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37974, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32226, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38171, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35020, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38210, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37171, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38785, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39340, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39431, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39509, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39600, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39691, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3912769) 33554432, #[(⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08875, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22530, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v22994, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26575, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27042, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v26760, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27109, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30926, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31078, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28156, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30566, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34875, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36853, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36802, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36899, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37913, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37974, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38265, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38346, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38910, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38953, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39027, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39118, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39340, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39431, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39509, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39600, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39691, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-23255767) 67108864, #[(⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08874, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26533, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32107, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27670, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32304, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28493, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32667, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33271, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32226, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38171, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35020, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38210, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37171, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38785, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38265, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38346, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38910, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38953, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39027, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39118, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39340, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39431, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39509, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39600, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39691, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2320825) 67108864, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03002, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10176, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v12720, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13302, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v10604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11411, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13778, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14224, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13470, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14619, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove128), (EN.Certificate.SharedKeys.v14774, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v15010, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15036, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15234, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15396, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-48993) 2097152, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03016, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05775, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v07976, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v08004, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10866, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10086, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove125), (EN.Certificate.SharedKeys.v11334, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13268, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v14203, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10176, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v13302, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v11411, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14224, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14619, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove128), (EN.Certificate.SharedKeys.v15010, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15036, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15396, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-384859) 16777216, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03007, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06539, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v08004, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10272, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove93), (EN.Certificate.SharedKeys.v10866, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12616, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove130), (EN.Certificate.SharedKeys.v13268, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13756, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14203, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11411, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13778, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14224, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15036, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15234, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15396, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-483303) 33554432, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03011, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06629, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v07976, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v10272, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove93), (EN.Certificate.SharedKeys.v10866, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10643, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11334, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13756, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14203, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12720, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13302, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v13778, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14224, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14774, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v15010, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15234, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15396, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03001 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3355663) 67108864, #[(⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03004, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08665, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10086, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove125), (EN.Certificate.SharedKeys.v10643, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11334, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12616, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove130), (EN.Certificate.SharedKeys.v13268, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13756, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14203, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13470, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14619, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove128), (EN.Certificate.SharedKeys.v14774, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v15010, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15036, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15234, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15396, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1151789) 67108864, #[(⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17819, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19598, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19653, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20990, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22807, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26831, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26897, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30818, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v22990, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27040, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v27100, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31077, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30576, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36855, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36902, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37975, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32108, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32305, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32675, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33272, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38744, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39432, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1456227) 67108864, #[(⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08885, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19598, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20088, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20990, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24834, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26831, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28231, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30818, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26573, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27040, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v30924, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31077, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34876, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36855, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37914, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37975, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27671, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32305, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29795, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33272, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v39028, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39341, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39432, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39692, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4181) 524288, #[(⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08884, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18535, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19653, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20088, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20990, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26454, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26897, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28231, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30818, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26749, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27100, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30924, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31077, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36902, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37914, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37975, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28508, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32675, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29795, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33272, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37080, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38744, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39028, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39510, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39692, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-235203) 33554432, #[(⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08883, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21901, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22807, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24834, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26831, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26454, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26897, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28231, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30818, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28170, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30576, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34876, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36855, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36902, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37914, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37975, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37080, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38744, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39185, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39341, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39432, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39510, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39692, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-335813) 33554432, #[(⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08882, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22523, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v22990, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26573, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27040, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v26749, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27100, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30924, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31077, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28170, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30576, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34876, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36855, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36902, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37914, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37975, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38257, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39028, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39185, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39341, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39432, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39510, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39692, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08880 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (71697) 16777216, #[(⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08881, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26534, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32108, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27671, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32305, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28508, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32675, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29795, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33272, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37080, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38744, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38257, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39028, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39185, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39341, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39432, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39510, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39692, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows10688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-31935) 4194304, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08893, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10182, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v12676, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13321, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v10478, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11425, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13664, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14243, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13622, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14635, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15241, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15403, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-375607) 33554432, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03031, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05799, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v08023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v08024, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10179, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v11422, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13320, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10182, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v13321, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v11425, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14243, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14635, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15403, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-166229) 16777216, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03026, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06462, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v08024, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10218, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove127), (EN.Certificate.SharedKeys.v10873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12673, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove130), (EN.Certificate.SharedKeys.v13320, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13662, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10478, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11425, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13664, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14243, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15241, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15403, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-158435) 67108864, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03027, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove109), (EN.Certificate.SharedKeys.v06461, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v08023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v10218, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove127), (EN.Certificate.SharedKeys.v10873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10475, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11422, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13662, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12676, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13321, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v13664, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14243, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15241, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15403, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03022 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-401441) 33554432, #[(⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03024, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove109), (EN.Certificate.SharedKeys.v08889, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10179, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v10475, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11422, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12673, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove130), (EN.Certificate.SharedKeys.v13320, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13662, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13622, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14635, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15241, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15403, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-45177) 8388608, #[(⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08893, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17820, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19645, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20991, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26833, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26884, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30820, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v23009, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27050, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v27108, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31092, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37976, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32112, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32310, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32663, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33284, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38176, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38215, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38352, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38952, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39120, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39433, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1414065) 67108864, #[(⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08892, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18197, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20092, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20991, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24846, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26833, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28235, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30820, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26596, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27050, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v30936, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31092, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37976, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27675, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32310, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29805, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33284, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35032, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38215, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v39029, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39120, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39342, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39433, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39693, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-103619) 33554432, #[(⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08891, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18521, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19645, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20092, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20991, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26443, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26884, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28235, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30820, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26758, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27108, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30936, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31092, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37976, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28488, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32663, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29805, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33284, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37071, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38952, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39029, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39120, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39511, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39693, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-375137) 67108864, #[(⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08890, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21875, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24846, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26833, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26443, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26884, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28235, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30820, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28154, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37976, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38176, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35032, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38215, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37071, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39186, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39342, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39433, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39511, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39693, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-729031) 67108864, #[(⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08889, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22546, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove61), (EN.Certificate.SharedKeys.v23009, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26596, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27050, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v26758, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27108, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30936, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31092, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28154, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30564, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37976, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38286, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38352, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38952, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39029, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39120, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39186, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39342, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39433, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39511, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39693, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08887 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-388961) 16777216, #[(⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08888, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26536, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32112, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27675, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32310, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28488, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32663, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29805, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33284, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38176, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35032, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38215, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37071, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38286, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38352, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38952, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39029, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39120, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39186, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39342, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39433, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39511, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39693, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2001047) 67108864, #[(⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1781, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03039, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10189, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v10492, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11438, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12708, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove130), (EN.Certificate.SharedKeys.v13327, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove73), (EN.Certificate.SharedKeys.v13678, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14256, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13564, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove115), (EN.Certificate.SharedKeys.v14641, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v15079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14846, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15246, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15408, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2563399) 67108864, #[(⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 4, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03051, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05805, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v08031, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove85), (EN.Certificate.SharedKeys.v08036, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove86), (EN.Certificate.SharedKeys.v10886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10189, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v11438, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13327, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove73), (EN.Certificate.SharedKeys.v14256, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10193, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v13332, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove89), (EN.Certificate.SharedKeys.v11442, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14269, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14641, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v15079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15408, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2474217) 67108864, #[(⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03046, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06469, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v08031, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove85), (EN.Certificate.SharedKeys.v10229, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove127), (EN.Certificate.SharedKeys.v10886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10492, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11438, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13678, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14256, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13332, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove89), (EN.Certificate.SharedKeys.v13702, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14269, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v15079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15246, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15408, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-549017) 33554432, #[(⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03042, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06503, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v08036, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove86), (EN.Certificate.SharedKeys.v10229, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove127), (EN.Certificate.SharedKeys.v10886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12708, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove130), (EN.Certificate.SharedKeys.v13327, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove73), (EN.Certificate.SharedKeys.v13678, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14256, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10517, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11442, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13702, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14269, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14846, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15246, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15408, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03037 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-488009) 33554432, #[(⟨5, 223, 4, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03038, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08749, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10193, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v12602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13332, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove89), (EN.Certificate.SharedKeys.v10517, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11442, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13702, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14269, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13564, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove115), (EN.Certificate.SharedKeys.v14641, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v15079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14846, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15246, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15408, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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

end EN.Certificate.ReplayDegreeRows.Rows10704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5416019) 67108864, #[(⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17821, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19603, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19646, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20993, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26834, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30822, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v22999, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27049, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v27099, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31090, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30567, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36897, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37977, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33285, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38351, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38874, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39121, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39799, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2674543) 67108864, #[(⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08899, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18198, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19603, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20093, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20993, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24849, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26834, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28237, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30822, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26593, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27049, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v30934, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31090, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34898, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37919, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37977, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27676, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29806, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33285, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35035, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37185, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38831, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38874, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v39030, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39121, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39343, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39694, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39799, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (316797) 67108864, #[(⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08898, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18522, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19646, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20093, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20993, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26445, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28237, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30822, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26747, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27099, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30934, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31090, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36897, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37919, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37977, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28490, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29806, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33285, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37185, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39030, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39121, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39512, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39694, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39799, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1992753) 67108864, #[(⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08897, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21881, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22798, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24849, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26834, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26445, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28237, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30822, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28157, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30567, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34898, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36897, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37919, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37977, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35035, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37185, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39187, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39343, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39512, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39694, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39799, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1856753) 67108864, #[(⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22537, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v22999, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26593, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27049, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v26747, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27099, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30934, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31090, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28157, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30567, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34898, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36897, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37919, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37977, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38273, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38351, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38831, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38874, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39030, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39121, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39187, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39343, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39512, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39694, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39799, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08894 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1108907) 33554432, #[(⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08895, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26537, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27676, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28490, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29806, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33285, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35035, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37185, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38273, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38351, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38831, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38874, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39030, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39121, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39187, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39265, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39343, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39434, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39512, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39694, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39799, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-251405) 67108864, #[(⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03060, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10208, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v10583, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11458, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13346, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove73), (EN.Certificate.SharedKeys.v13772, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14284, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13524, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove115), (EN.Certificate.SharedKeys.v14637, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove116), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15252, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1396261) 33554432, #[(⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05812, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v08044, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove85), (EN.Certificate.SharedKeys.v08062, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove86), (EN.Certificate.SharedKeys.v10919, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10208, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v11458, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13346, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove73), (EN.Certificate.SharedKeys.v14284, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10180, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v13364, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove89), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14637, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove116), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-34367) 2097152, #[(⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03067, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06511, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v08044, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove85), (EN.Certificate.SharedKeys.v10250, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove127), (EN.Certificate.SharedKeys.v10919, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10583, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11458, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13772, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14284, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12588, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13364, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove89), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15252, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1531569) 33554432, #[(⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03063, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06650, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v08062, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove86), (EN.Certificate.SharedKeys.v10250, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove127), (EN.Certificate.SharedKeys.v10919, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13346, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove73), (EN.Certificate.SharedKeys.v13772, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14284, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10706, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15252, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03058 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-74195) 8388608, #[(⟨5, 223, 6, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03059, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08714, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10180, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v12588, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13364, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove89), (EN.Certificate.SharedKeys.v10706, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13524, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove115), (EN.Certificate.SharedKeys.v14637, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove116), (EN.Certificate.SharedKeys.v14784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v15105, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove129), (EN.Certificate.SharedKeys.v15122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15252, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15414, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-445397) 33554432, #[(⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17822, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19650, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20994, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26836, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26895, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v22995, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27048, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36862, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32117, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32316, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32672, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33290, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38180, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38743, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v38794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38350, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38948, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39266, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39435, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39800, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-7399) 524288, #[(⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18199, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20994, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24855, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26836, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28246, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26591, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27048, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v30932, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36862, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27680, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32316, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29810, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33290, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35044, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37190, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v39031, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39435, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39695, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39800, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-55525) 4194304, #[(⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18529, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19650, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20994, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26450, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26895, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28246, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26745, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30932, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28505, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32672, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29810, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33290, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38743, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37190, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38948, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39031, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39513, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39695, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39800, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1248869) 33554432, #[(⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08904, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21902, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24855, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26836, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26450, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26895, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28246, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28175, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36862, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38180, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35044, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38743, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37190, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39188, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39266, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39435, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39513, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39695, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39800, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-217123) 16777216, #[(⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08903, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22531, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v22995, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26591, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27048, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v26745, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27097, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30932, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31089, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28175, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30579, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36862, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37978, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38266, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38350, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38948, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39031, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39188, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39266, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39435, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39513, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39695, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39800, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows10720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08901 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-713155) 33554432, #[(⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08902, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26539, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32117, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27680, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32316, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28505, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32672, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29810, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33290, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38180, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35044, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38743, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37190, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38266, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38350, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38948, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39031, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39188, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39266, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39435, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39513, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39695, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39800, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-58141) 8388608, #[(⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove131), (EN.Certificate.SharedKeys.v08914, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove132), (EN.Certificate.SharedKeys.v10731, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove133), (EN.Certificate.SharedKeys.v10875, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove134), (EN.Certificate.SharedKeys.v11639, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove135), (EN.Certificate.SharedKeys.v13419, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove136), (EN.Certificate.SharedKeys.v14106, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove137), (EN.Certificate.SharedKeys.v14245, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove138), (EN.Certificate.SharedKeys.v14422, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove139), (EN.Certificate.SharedKeys.v13832, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove140), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove141), (EN.Certificate.SharedKeys.v15048, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove142), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove143), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove144), (EN.Certificate.SharedKeys.v15568, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove145), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove146), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove147)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-615131) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03353, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove131), (EN.Certificate.SharedKeys.v06859, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove148), (EN.Certificate.SharedKeys.v08160, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove149), (EN.Certificate.SharedKeys.v10731, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove133), (EN.Certificate.SharedKeys.v11639, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove135), (EN.Certificate.SharedKeys.v10796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove150), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove151), (EN.Certificate.SharedKeys.v14106, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove137), (EN.Certificate.SharedKeys.v14422, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove139), (EN.Certificate.SharedKeys.v13236, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove152), (EN.Certificate.SharedKeys.v14555, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove153), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove141), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove143), (EN.Certificate.SharedKeys.v15017, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove154), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove155), (EN.Certificate.SharedKeys.v15568, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove145), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove147)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-56081) 8388608, #[(⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03348, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove131), (EN.Certificate.SharedKeys.v06970, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove156), (EN.Certificate.SharedKeys.v08160, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove149), (EN.Certificate.SharedKeys.v10875, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove134), (EN.Certificate.SharedKeys.v11639, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove135), (EN.Certificate.SharedKeys.v10894, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove157), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove151), (EN.Certificate.SharedKeys.v14245, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove138), (EN.Certificate.SharedKeys.v14422, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove139), (EN.Certificate.SharedKeys.v13366, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove158), (EN.Certificate.SharedKeys.v14555, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove153), (EN.Certificate.SharedKeys.v15048, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove142), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove143), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove159), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove155), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove146), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove147)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-123787) 16777216, #[(⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03343, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove131), (EN.Certificate.SharedKeys.v09051, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove160), (EN.Certificate.SharedKeys.v10796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove150), (EN.Certificate.SharedKeys.v10894, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove157), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove151), (EN.Certificate.SharedKeys.v13419, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove136), (EN.Certificate.SharedKeys.v14106, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove137), (EN.Certificate.SharedKeys.v14245, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove138), (EN.Certificate.SharedKeys.v14422, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove139), (EN.Certificate.SharedKeys.v14040, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove161), (EN.Certificate.SharedKeys.v15017, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove154), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove159), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove155), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove144), (EN.Certificate.SharedKeys.v15568, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove145), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove146), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove147)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03341 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-551805) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03342, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove131), (EN.Certificate.SharedKeys.v12104, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove162), (EN.Certificate.SharedKeys.v13236, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove152), (EN.Certificate.SharedKeys.v13366, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove158), (EN.Certificate.SharedKeys.v14555, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove153), (EN.Certificate.SharedKeys.v13832, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove140), (EN.Certificate.SharedKeys.v14885, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove141), (EN.Certificate.SharedKeys.v15048, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove142), (EN.Certificate.SharedKeys.v15292, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove143), (EN.Certificate.SharedKeys.v14040, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove161), (EN.Certificate.SharedKeys.v15017, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove154), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove159), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove155), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove144), (EN.Certificate.SharedKeys.v15568, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove145), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove146), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove147)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (7377) 2097152, #[(⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08914, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove163), (EN.Certificate.SharedKeys.v17823, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove164), (EN.Certificate.SharedKeys.v19660, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove165), (EN.Certificate.SharedKeys.v19671, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove166), (EN.Certificate.SharedKeys.v20995, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove167), (EN.Certificate.SharedKeys.v22851, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove168), (EN.Certificate.SharedKeys.v26905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove169), (EN.Certificate.SharedKeys.v26917, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove170), (EN.Certificate.SharedKeys.v30827, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove171), (EN.Certificate.SharedKeys.v23076, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove172), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove173), (EN.Certificate.SharedKeys.v27130, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove174), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove175), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove176), (EN.Certificate.SharedKeys.v36909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove177), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove178), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove179), (EN.Certificate.SharedKeys.v32559, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove180), (EN.Certificate.SharedKeys.v32786, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove181), (EN.Certificate.SharedKeys.v32824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove182), (EN.Certificate.SharedKeys.v33886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove183), (EN.Certificate.SharedKeys.v38191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove184), (EN.Certificate.SharedKeys.v38760, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove185), (EN.Certificate.SharedKeys.v38766, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove186), (EN.Certificate.SharedKeys.v39808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove187), (EN.Certificate.SharedKeys.v38404, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove188), (EN.Certificate.SharedKeys.v39045, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove189), (EN.Certificate.SharedKeys.v39057, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove190), (EN.Certificate.SharedKeys.v39861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove191), (EN.Certificate.SharedKeys.v39977, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove192), (EN.Certificate.SharedKeys.v40155, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove193), (EN.Certificate.SharedKeys.v40164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove194), (EN.Certificate.SharedKeys.v40314, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove195)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-11931) 16777216, #[(⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08913, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove163), (EN.Certificate.SharedKeys.v18557, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove196), (EN.Certificate.SharedKeys.v19660, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove165), (EN.Certificate.SharedKeys.v20391, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove197), (EN.Certificate.SharedKeys.v20995, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove167), (EN.Certificate.SharedKeys.v26459, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove198), (EN.Certificate.SharedKeys.v26905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove169), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove199), (EN.Certificate.SharedKeys.v30827, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove171), (EN.Certificate.SharedKeys.v26773, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove200), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove173), (EN.Certificate.SharedKeys.v30939, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove201), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove175), (EN.Certificate.SharedKeys.v36817, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove202), (EN.Certificate.SharedKeys.v36909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove177), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove203), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove179), (EN.Certificate.SharedKeys.v28720, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove204), (EN.Certificate.SharedKeys.v32786, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove181), (EN.Certificate.SharedKeys.v29950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove205), (EN.Certificate.SharedKeys.v33886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove183), (EN.Certificate.SharedKeys.v37139, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove206), (EN.Certificate.SharedKeys.v38760, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove185), (EN.Certificate.SharedKeys.v37517, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove207), (EN.Certificate.SharedKeys.v39808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove187), (EN.Certificate.SharedKeys.v38954, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove208), (EN.Certificate.SharedKeys.v39045, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove189), (EN.Certificate.SharedKeys.v39824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove209), (EN.Certificate.SharedKeys.v39861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove191), (EN.Certificate.SharedKeys.v40050, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove210), (EN.Certificate.SharedKeys.v40155, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove193), (EN.Certificate.SharedKeys.v40238, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove211), (EN.Certificate.SharedKeys.v40314, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove195)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (8453) 67108864, #[(⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08912, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove163), (EN.Certificate.SharedKeys.v18597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove212), (EN.Certificate.SharedKeys.v19671, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove166), (EN.Certificate.SharedKeys.v20391, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove197), (EN.Certificate.SharedKeys.v20995, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove167), (EN.Certificate.SharedKeys.v26466, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove213), (EN.Certificate.SharedKeys.v26917, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove170), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove199), (EN.Certificate.SharedKeys.v30827, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove171), (EN.Certificate.SharedKeys.v26784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove214), (EN.Certificate.SharedKeys.v27130, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove174), (EN.Certificate.SharedKeys.v30939, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove201), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove175), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove215), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove178), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove203), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove179), (EN.Certificate.SharedKeys.v28754, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove216), (EN.Certificate.SharedKeys.v32824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove182), (EN.Certificate.SharedKeys.v29950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove205), (EN.Certificate.SharedKeys.v33886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove183), (EN.Certificate.SharedKeys.v37177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove217), (EN.Certificate.SharedKeys.v38766, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove186), (EN.Certificate.SharedKeys.v37517, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove207), (EN.Certificate.SharedKeys.v39808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove187), (EN.Certificate.SharedKeys.v38966, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove218), (EN.Certificate.SharedKeys.v39057, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove190), (EN.Certificate.SharedKeys.v39824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove209), (EN.Certificate.SharedKeys.v39861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove191), (EN.Certificate.SharedKeys.v40059, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove219), (EN.Certificate.SharedKeys.v40164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove194), (EN.Certificate.SharedKeys.v40238, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove211), (EN.Certificate.SharedKeys.v40314, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove195)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-230751) 33554432, #[(⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08911, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove163), (EN.Certificate.SharedKeys.v22505, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove220), (EN.Certificate.SharedKeys.v22851, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove168), (EN.Certificate.SharedKeys.v26459, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove198), (EN.Certificate.SharedKeys.v26905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove169), (EN.Certificate.SharedKeys.v26466, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove213), (EN.Certificate.SharedKeys.v26917, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove170), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove199), (EN.Certificate.SharedKeys.v30827, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove171), (EN.Certificate.SharedKeys.v30332, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove221), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove176), (EN.Certificate.SharedKeys.v36817, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove202), (EN.Certificate.SharedKeys.v36909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove177), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove215), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove178), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove203), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove179), (EN.Certificate.SharedKeys.v37015, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove222), (EN.Certificate.SharedKeys.v38191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove184), (EN.Certificate.SharedKeys.v37139, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove206), (EN.Certificate.SharedKeys.v38760, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove185), (EN.Certificate.SharedKeys.v37177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove217), (EN.Certificate.SharedKeys.v38766, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove186), (EN.Certificate.SharedKeys.v37517, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove207), (EN.Certificate.SharedKeys.v39808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove187), (EN.Certificate.SharedKeys.v39916, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove223), (EN.Certificate.SharedKeys.v39977, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove192), (EN.Certificate.SharedKeys.v40050, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove210), (EN.Certificate.SharedKeys.v40155, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove193), (EN.Certificate.SharedKeys.v40059, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove219), (EN.Certificate.SharedKeys.v40164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove194), (EN.Certificate.SharedKeys.v40238, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove211), (EN.Certificate.SharedKeys.v40314, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove195)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-221541) 67108864, #[(⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08910, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove163), (EN.Certificate.SharedKeys.v22578, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove224), (EN.Certificate.SharedKeys.v23076, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove172), (EN.Certificate.SharedKeys.v26773, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove200), (EN.Certificate.SharedKeys.v27118, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove173), (EN.Certificate.SharedKeys.v26784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove214), (EN.Certificate.SharedKeys.v27130, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove174), (EN.Certificate.SharedKeys.v30939, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove201), (EN.Certificate.SharedKeys.v31095, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove175), (EN.Certificate.SharedKeys.v30332, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove221), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove176), (EN.Certificate.SharedKeys.v36817, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove202), (EN.Certificate.SharedKeys.v36909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove177), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove215), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove178), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove203), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove179), (EN.Certificate.SharedKeys.v38353, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove225), (EN.Certificate.SharedKeys.v38404, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove188), (EN.Certificate.SharedKeys.v38954, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove208), (EN.Certificate.SharedKeys.v39045, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove189), (EN.Certificate.SharedKeys.v38966, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove218), (EN.Certificate.SharedKeys.v39057, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove190), (EN.Certificate.SharedKeys.v39824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove209), (EN.Certificate.SharedKeys.v39861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove191), (EN.Certificate.SharedKeys.v39916, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove223), (EN.Certificate.SharedKeys.v39977, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove192), (EN.Certificate.SharedKeys.v40050, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove210), (EN.Certificate.SharedKeys.v40155, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove193), (EN.Certificate.SharedKeys.v40059, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove219), (EN.Certificate.SharedKeys.v40164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove194), (EN.Certificate.SharedKeys.v40238, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove211), (EN.Certificate.SharedKeys.v40314, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove195)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08908 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1505683) 67108864, #[(⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove163), (EN.Certificate.SharedKeys.v28108, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove226), (EN.Certificate.SharedKeys.v32559, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove180), (EN.Certificate.SharedKeys.v28720, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove204), (EN.Certificate.SharedKeys.v32786, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove181), (EN.Certificate.SharedKeys.v28754, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove216), (EN.Certificate.SharedKeys.v32824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove182), (EN.Certificate.SharedKeys.v29950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove205), (EN.Certificate.SharedKeys.v33886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove183), (EN.Certificate.SharedKeys.v37015, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove222), (EN.Certificate.SharedKeys.v38191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove184), (EN.Certificate.SharedKeys.v37139, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove206), (EN.Certificate.SharedKeys.v38760, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove185), (EN.Certificate.SharedKeys.v37177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove217), (EN.Certificate.SharedKeys.v38766, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove186), (EN.Certificate.SharedKeys.v37517, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove207), (EN.Certificate.SharedKeys.v39808, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove187), (EN.Certificate.SharedKeys.v38353, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove225), (EN.Certificate.SharedKeys.v38404, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove188), (EN.Certificate.SharedKeys.v38954, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove208), (EN.Certificate.SharedKeys.v39045, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove189), (EN.Certificate.SharedKeys.v38966, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove218), (EN.Certificate.SharedKeys.v39057, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove190), (EN.Certificate.SharedKeys.v39824, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove209), (EN.Certificate.SharedKeys.v39861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove191), (EN.Certificate.SharedKeys.v39916, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove223), (EN.Certificate.SharedKeys.v39977, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove192), (EN.Certificate.SharedKeys.v40050, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove210), (EN.Certificate.SharedKeys.v40155, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove193), (EN.Certificate.SharedKeys.v40059, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove219), (EN.Certificate.SharedKeys.v40164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove194), (EN.Certificate.SharedKeys.v40238, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove211), (EN.Certificate.SharedKeys.v40314, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove195)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-477535) 33554432, #[(⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03402, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove131), (EN.Certificate.SharedKeys.v08920, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove132), (EN.Certificate.SharedKeys.v10764, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove133), (EN.Certificate.SharedKeys.v10764, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove227), (EN.Certificate.SharedKeys.v11658, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove135), (EN.Certificate.SharedKeys.v13425, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove228), (EN.Certificate.SharedKeys.v14133, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove137), (EN.Certificate.SharedKeys.v14133, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove138), (EN.Certificate.SharedKeys.v14440, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove139), (EN.Certificate.SharedKeys.v13838, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove140), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove141), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove229), (EN.Certificate.SharedKeys.v15318, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove143), (EN.Certificate.SharedKeys.v15463, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove230), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove145), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove146), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove147)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-535371) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03406, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove231), (EN.Certificate.SharedKeys.v06886, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove148), (EN.Certificate.SharedKeys.v08178, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove149), (EN.Certificate.SharedKeys.v10764, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove133), (EN.Certificate.SharedKeys.v11658, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove135), (EN.Certificate.SharedKeys.v10814, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove150), (EN.Certificate.SharedKeys.v11703, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove151), (EN.Certificate.SharedKeys.v14133, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove137), (EN.Certificate.SharedKeys.v14440, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove139), (EN.Certificate.SharedKeys.v13270, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove152), (EN.Certificate.SharedKeys.v14571, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove153), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove141), (EN.Certificate.SharedKeys.v15318, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove143), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove154), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove155), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove145), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove147)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-535371) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-150301) 33554432, #[(⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03401, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove131), (EN.Certificate.SharedKeys.v09065, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove160), (EN.Certificate.SharedKeys.v10814, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove150), (EN.Certificate.SharedKeys.v10814, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove157), (EN.Certificate.SharedKeys.v11703, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove151), (EN.Certificate.SharedKeys.v13425, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove228), (EN.Certificate.SharedKeys.v14133, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove137), (EN.Certificate.SharedKeys.v14133, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove138), (EN.Certificate.SharedKeys.v14440, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove139), (EN.Certificate.SharedKeys.v14047, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove161), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove154), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove159), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove155), (EN.Certificate.SharedKeys.v15463, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove230), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove145), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove146), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove147)]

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

end EN.Certificate.ReplayDegreeRows.Rows10736
end
