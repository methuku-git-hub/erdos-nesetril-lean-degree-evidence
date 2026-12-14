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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1709001) 67108864, #[(⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08834, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21899, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22805, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24827, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26816, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26446, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove101), (EN.Certificate.SharedKeys.v26880, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28197, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30807, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28179, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30581, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34889, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36855, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove99), (EN.Certificate.SharedKeys.v36799, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36891, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37903, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37965, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32258, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38151, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35017, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38187, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37058, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38725, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37134, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38754, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39178, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39256, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39334, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39425, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39503, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39594, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39685, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1253701) 67108864, #[(⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08833, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22536, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v22997, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26579, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27040, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove10), (EN.Certificate.SharedKeys.v26746, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27091, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30918, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31064, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28179, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30581, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34889, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36855, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove99), (EN.Certificate.SharedKeys.v36799, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36891, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37903, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37965, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38271, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38341, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38825, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38903, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38946, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39021, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39112, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39178, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39256, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39334, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39425, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39503, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39594, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39685, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2738897) 67108864, #[(⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08832, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26519, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32087, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27641, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32271, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28481, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32645, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29761, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33234, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32258, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38151, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35017, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38187, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37058, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove54), (EN.Certificate.SharedKeys.v38725, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37134, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38754, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38271, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38341, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38825, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38903, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38946, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39021, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39112, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39178, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39256, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39334, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39425, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39503, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39594, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39685, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-260807) 33554432, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02787, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08844, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v12648, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v10660, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13663, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14104, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14685, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14881, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14783, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15127, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-362395) 67108864, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02801, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v07868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v07913, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10727, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10052, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v11257, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13140, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v14052, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v13191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v11344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14104, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14881, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-132621) 67108864, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06588, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v07913, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10217, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove93), (EN.Certificate.SharedKeys.v10727, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12587, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13140, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13624, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14052, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10660, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13663, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14104, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14783, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15127, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-437257) 67108864, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06405, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v07868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v10217, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove93), (EN.Certificate.SharedKeys.v10727, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10412, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11257, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13624, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14052, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12648, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v13663, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14104, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14685, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14881, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15127, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-814255) 33554432, #[(⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02789, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08805, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10052, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v10412, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11257, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12587, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13140, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13624, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14052, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13604, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14685, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14881, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14783, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15127, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15289, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-876031) 67108864, #[(⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08844, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17813, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19590, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19657, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20982, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22788, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26818, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26899, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30809, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v23007, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27043, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v27115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30557, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36842, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36903, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32099, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32295, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32687, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33260, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38202, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38347, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38948, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39257, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39426, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39595, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (80227) 33554432, #[(⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08843, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19590, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20982, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24801, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26818, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30809, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26582, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27043, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v30928, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34863, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36842, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27654, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32295, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33260, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35003, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38202, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v39022, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39335, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39426, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39686, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-111193) 16777216, #[(⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08842, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18554, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19657, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20982, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26455, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove101), (EN.Certificate.SharedKeys.v26899, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30809, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26772, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30928, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36810, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36903, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28518, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32687, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33260, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37071, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38948, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39022, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39504, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39595, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39686, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-43443) 16777216, #[(⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08841, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21867, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22788, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24801, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26818, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26455, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove101), (EN.Certificate.SharedKeys.v26899, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30809, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28145, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30557, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34863, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36842, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36810, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36903, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32210, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35003, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38202, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37071, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39179, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39257, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39335, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39426, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39504, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39595, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39686, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-284107) 67108864, #[(⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08840, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22543, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v23007, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26582, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27043, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v26772, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30928, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28145, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30557, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34863, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36842, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36810, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36903, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38347, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38948, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39022, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39179, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39257, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39335, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39426, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39504, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39595, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39686, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1020749) 33554432, #[(⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08839, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26521, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32099, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27654, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32295, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28518, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32687, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33260, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32210, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35003, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38202, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37071, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38735, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38347, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38948, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39022, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39179, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39257, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39335, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39426, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39504, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39595, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39686, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39791, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1157359) 67108864, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02821, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08851, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v12660, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13204, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v10667, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11357, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13677, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14124, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13503, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14607, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove122), (EN.Certificate.SharedKeys.v14689, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14893, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v14969, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15139, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15301, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-373187) 16777216, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02835, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05700, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v07880, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v07926, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10746, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10059, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v11263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13152, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v14065, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10122, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v13204, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v11357, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14124, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14607, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove122), (EN.Certificate.SharedKeys.v14893, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14969, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15301, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-534797) 67108864, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v07926, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10227, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove93), (EN.Certificate.SharedKeys.v10746, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13152, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13636, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14065, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10667, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11357, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13677, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14124, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v14969, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15139, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15301, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-567969) 33554432, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06440, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v07880, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v10227, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove93), (EN.Certificate.SharedKeys.v10746, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10440, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13636, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14065, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12660, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13204, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v13677, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14124, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14689, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14893, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15139, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15301, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-251827) 67108864, #[(⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02823, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08679, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10059, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v10440, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12601, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13152, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13636, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14065, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13503, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14607, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove122), (EN.Certificate.SharedKeys.v14689, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14893, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14790, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v14969, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15139, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15301, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1732177) 67108864, #[(⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08851, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17814, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19591, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19658, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20984, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26820, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30811, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v22993, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27038, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v27113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31075, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30560, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36843, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36904, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37967, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32100, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38203, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38870, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39114, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-665071) 33554432, #[(⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08850, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18173, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19591, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20080, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20984, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24804, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26820, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28213, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30811, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26571, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27038, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v30923, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31075, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34864, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36843, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37967, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27656, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29785, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35005, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38203, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38827, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38870, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v39023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39114, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39336, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39687, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1248329) 67108864, #[(⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08849, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18555, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19658, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20080, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20984, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26456, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove101), (EN.Certificate.SharedKeys.v26900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28213, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30811, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26769, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30923, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31075, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36811, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36904, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37967, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28519, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29785, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39114, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39505, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39687, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1499823) 67108864, #[(⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08848, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21873, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24804, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26820, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26456, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove101), (EN.Certificate.SharedKeys.v26900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28213, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30811, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28148, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30560, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34864, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36843, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36811, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36904, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37967, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32217, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35005, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38203, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39180, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39336, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39505, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39687, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1917571) 67108864, #[(⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08847, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22528, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v22993, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26571, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27038, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v26769, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27113, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30923, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31075, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28148, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30560, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34864, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36843, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36811, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36904, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37967, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38827, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38870, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39114, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39180, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39336, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39505, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39687, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3343663) 67108864, #[(⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08846, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26523, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32100, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27656, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28519, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29785, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32217, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35005, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38203, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37072, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38736, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38344, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38827, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38870, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39023, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39114, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39180, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39258, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39336, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39505, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39596, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39687, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-299503) 33554432, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02863, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08858, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10128, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v12655, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13210, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v10506, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11364, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13684, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14131, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13616, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14616, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14704, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v14921, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v14997, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15339, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1126591) 67108864, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02877, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05721, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v07893, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v07932, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10760, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10085, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v11282, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13165, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v14077, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10128, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v13210, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v11364, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14131, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14616, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14921, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14997, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15339, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-96941) 16777216, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06483, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v07932, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10222, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove120), (EN.Certificate.SharedKeys.v10760, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12615, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13165, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13629, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14077, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10506, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11364, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13684, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14131, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v14997, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15339, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (163747) 33554432, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06412, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v07893, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v10222, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove120), (EN.Certificate.SharedKeys.v10760, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10419, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11282, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13629, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14077, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12655, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13210, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v13684, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14131, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14704, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v14921, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15339, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (261239) 67108864, #[(⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02865, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10085, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v10419, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11282, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12615, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13165, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13629, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14077, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13616, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14616, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove77), (EN.Certificate.SharedKeys.v14704, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v14921, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v14997, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15339, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-424457) 33554432, #[(⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08858, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17815, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19593, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19648, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20985, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22789, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26821, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26887, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30812, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v23008, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27047, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v27110, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31083, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30558, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36847, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36898, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37970, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32101, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32297, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32666, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38204, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38737, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39428, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39793, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1599525) 67108864, #[(⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08857, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19593, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20081, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20985, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24807, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26821, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28214, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30812, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26586, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27047, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v30930, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31083, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36847, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37970, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27657, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32297, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29787, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35007, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38204, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37163, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v39024, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39337, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39428, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39793, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows10640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-120725) 8388608, #[(⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08856, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18527, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19648, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20081, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20985, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26447, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26887, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28214, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30812, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26762, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27110, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30930, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31083, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36800, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36898, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37970, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28492, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32666, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29787, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37073, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38737, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37163, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39024, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39506, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39793, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-787231) 33554432, #[(⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08855, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22789, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24807, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26821, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26447, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26887, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28214, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30812, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28146, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30558, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36847, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36800, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36898, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37970, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35007, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38204, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37073, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38737, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37163, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39181, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39337, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39428, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39506, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39793, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1520047) 67108864, #[(⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08854, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22545, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v23008, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26586, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27047, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v26762, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27110, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30930, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31083, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28146, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30558, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36847, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36800, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36898, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37970, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39024, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39181, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39337, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39428, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39506, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39793, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1399911) 33554432, #[(⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08853, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26524, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32101, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27657, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32297, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28492, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32666, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29787, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33263, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35007, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38204, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37073, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38737, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v37163, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39024, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39181, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39259, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39337, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39428, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39506, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39793, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1363731) 33554432, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02905, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08865, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10135, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v12667, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v10597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11378, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13696, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14145, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13550, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14629, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove122), (EN.Certificate.SharedKeys.v14715, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v14949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14803, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v15004, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15353, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-678929) 33554432, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02919, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05735, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v07906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v07939, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10788, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10099, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v11295, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v14096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10135, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove88), (EN.Certificate.SharedKeys.v13216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v11378, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14145, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14629, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove122), (EN.Certificate.SharedKeys.v14949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15004, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15353, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1185817) 67108864, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02910, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06525, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v07939, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10241, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove120), (EN.Certificate.SharedKeys.v10788, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12629, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13650, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11378, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13696, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14145, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14803, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v15004, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15353, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-74791) 16777216, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02914, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06454, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v07906, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v10241, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove120), (EN.Certificate.SharedKeys.v10788, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10461, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11295, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13650, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12667, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v13696, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14145, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14715, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v14949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15353, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2900263) 67108864, #[(⟨5, 223, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08728, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10099, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove69), (EN.Certificate.SharedKeys.v10461, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11295, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12629, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13177, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13650, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14096, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13550, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14629, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove122), (EN.Certificate.SharedKeys.v14715, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove119), (EN.Certificate.SharedKeys.v14949, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14803, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v15004, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15191, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15353, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-470991) 33554432, #[(⟨6, 1781, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08865, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17816, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19594, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19652, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20987, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22793, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26822, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30814, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v22998, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27045, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v27101, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31082, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30561, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36849, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36901, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37971, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32102, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32298, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32674, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38165, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38205, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v38779, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38348, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38951, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39116, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39429, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39598, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1145023) 67108864, #[(⟨6, 1781, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08864, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18178, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19594, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20082, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20987, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24810, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26822, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30814, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26584, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27045, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v30929, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31082, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36849, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37910, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37971, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27658, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32298, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29788, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35010, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38205, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38779, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v39025, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39116, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39338, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39429, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39689, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2486201) 67108864, #[(⟨6, 1781, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08863, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18534, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19652, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20082, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20987, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26452, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30814, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26751, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27101, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30929, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31082, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36806, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36901, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37910, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37971, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28507, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32674, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29788, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38779, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38908, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38951, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39025, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39116, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39507, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39598, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39689, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-421195) 33554432, #[(⟨6, 1781, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08862, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21874, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22793, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24810, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26822, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26452, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove50), (EN.Certificate.SharedKeys.v26896, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28216, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30814, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28149, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30561, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36849, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36806, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36901, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37910, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37971, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32219, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38165, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35010, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38205, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38779, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39182, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39338, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39429, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39507, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39598, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39689, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-677353) 33554432, #[(⟨6, 1781, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08861, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22535, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v22998, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26584, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27045, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v26751, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27101, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30929, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31082, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28149, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30561, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36849, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36806, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove52), (EN.Certificate.SharedKeys.v36901, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37910, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37971, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38270, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38348, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38908, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38951, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39025, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39116, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39182, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39338, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39429, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39507, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39598, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39689, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1783221) 33554432, #[(⟨6, 1781, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08860, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26525, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32102, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27658, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32298, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28507, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32674, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29788, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33264, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32219, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38165, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35010, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38205, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37164, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38779, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38270, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38348, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove113), (EN.Certificate.SharedKeys.v38872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove111), (EN.Certificate.SharedKeys.v38908, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove55), (EN.Certificate.SharedKeys.v38951, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39025, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39116, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39182, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39260, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39338, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39429, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39507, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39598, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39689, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39794, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (209563) 67108864, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02926, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10143, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v12713, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13290, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v10688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11398, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13771, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13463, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove124), (EN.Certificate.SharedKeys.v14721, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14956, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v15018, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15198, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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

end EN.Certificate.ReplayDegreeRows.Rows10656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-444027) 67108864, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02940, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05742, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v07950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v07984, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10053, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove125), (EN.Certificate.SharedKeys.v11302, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13234, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v14172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10143, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v13290, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v11398, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove124), (EN.Certificate.SharedKeys.v14956, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15018, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-509695) 33554432, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02931, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06637, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v07984, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10248, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove93), (EN.Certificate.SharedKeys.v10826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12672, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13234, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11398, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13771, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v15018, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15198, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (56669) 16777216, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02935, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06615, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v07950, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v10248, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove93), (EN.Certificate.SharedKeys.v10826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10622, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11302, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12713, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove94), (EN.Certificate.SharedKeys.v13290, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v13771, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove95), (EN.Certificate.SharedKeys.v14211, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14721, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14956, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15198, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (527) 131072, #[(⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02928, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08658, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10053, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove125), (EN.Certificate.SharedKeys.v10622, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11302, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12672, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13234, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove74), (EN.Certificate.SharedKeys.v14172, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13463, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14602, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove124), (EN.Certificate.SharedKeys.v14721, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14956, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v15018, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove81), (EN.Certificate.SharedKeys.v15198, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-793869) 67108864, #[(⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17817, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19595, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19659, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20988, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22806, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26902, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30816, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v22989, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27036, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v27112, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30575, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36850, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32106, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32303, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32693, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33269, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38170, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38209, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38743, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v38784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38343, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38952, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39117, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39430, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39599, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39795, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-533513) 67108864, #[(⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18179, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove33), (EN.Certificate.SharedKeys.v19595, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v20085, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20988, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v24828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v28228, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30816, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26569, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27036, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v30921, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v34871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36850, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v37911, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v27669, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32303, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v29792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33269, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v35018, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38209, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v39026, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39117, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39339, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39430, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39690, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39795, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-182143) 33554432, #[(⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08870, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v18556, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove49), (EN.Certificate.SharedKeys.v19659, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20085, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove34), (EN.Certificate.SharedKeys.v20988, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v26457, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove101), (EN.Certificate.SharedKeys.v26902, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28228, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30816, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v26767, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27112, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30921, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37911, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v28523, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32693, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33269, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v37079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38743, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38952, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39026, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39117, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39508, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39599, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39690, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39795, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-59231) 8388608, #[(⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v21900, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove57), (EN.Certificate.SharedKeys.v22806, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v24828, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove35), (EN.Certificate.SharedKeys.v26829, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26457, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove101), (EN.Certificate.SharedKeys.v26902, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v28228, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove36), (EN.Certificate.SharedKeys.v30816, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v28169, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30575, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36850, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37911, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32259, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38170, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35018, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38209, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38743, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v39183, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39339, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39430, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39508, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39599, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39690, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39795, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-125221) 8388608, #[(⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08868, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v22522, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove65), (EN.Certificate.SharedKeys.v22989, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v26569, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove37), (EN.Certificate.SharedKeys.v27036, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v26767, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove51), (EN.Certificate.SharedKeys.v27112, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v30921, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove38), (EN.Certificate.SharedKeys.v31074, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v28169, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove58), (EN.Certificate.SharedKeys.v30575, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v34871, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove39), (EN.Certificate.SharedKeys.v36850, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove102), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37911, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove40), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v38256, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38343, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38952, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39026, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39117, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39183, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39339, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39430, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39508, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39599, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39690, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39795, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-167443) 4194304, #[(⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08867, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v26532, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove63), (EN.Certificate.SharedKeys.v32106, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v27669, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove41), (EN.Certificate.SharedKeys.v32303, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v28523, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove53), (EN.Certificate.SharedKeys.v32693, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v29792, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove42), (EN.Certificate.SharedKeys.v33269, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v32259, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove59), (EN.Certificate.SharedKeys.v38170, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v35018, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove43), (EN.Certificate.SharedKeys.v38209, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v37079, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove103), (EN.Certificate.SharedKeys.v38743, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove110), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove44), (EN.Certificate.SharedKeys.v38784, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38256, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove66), (EN.Certificate.SharedKeys.v38343, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38826, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove45), (EN.Certificate.SharedKeys.v38869, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38909, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove114), (EN.Certificate.SharedKeys.v38952, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove112), (EN.Certificate.SharedKeys.v39026, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove46), (EN.Certificate.SharedKeys.v39117, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39183, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove60), (EN.Certificate.SharedKeys.v39261, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39339, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove47), (EN.Certificate.SharedKeys.v39430, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39508, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove56), (EN.Certificate.SharedKeys.v39599, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39690, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove48), (EN.Certificate.SharedKeys.v39795, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-7764459) 67108864, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02960, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08879, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove98), (EN.Certificate.SharedKeys.v10169, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v12701, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13296, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v10513, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11405, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13697, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14217, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v13517, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14630, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove124), (EN.Certificate.SharedKeys.v14746, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14982, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14835, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v15029, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15382, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-396055) 16777216, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02974, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v05761, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove84), (EN.Certificate.SharedKeys.v07963, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v07997, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10838, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10100, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove125), (EN.Certificate.SharedKeys.v11321, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13254, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v14184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10169, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove117), (EN.Certificate.SharedKeys.v13296, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v11405, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v14217, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14630, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove124), (EN.Certificate.SharedKeys.v14982, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15029, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15382, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-351689) 8388608, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02965, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06497, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove96), (EN.Certificate.SharedKeys.v07997, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove107), (EN.Certificate.SharedKeys.v10242, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove127), (EN.Certificate.SharedKeys.v10838, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v12686, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13254, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v10513, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove97), (EN.Certificate.SharedKeys.v11405, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove90), (EN.Certificate.SharedKeys.v13697, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14217, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14835, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v15029, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15382, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-790181) 67108864, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02969, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v06489, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove92), (EN.Certificate.SharedKeys.v07963, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove106), (EN.Certificate.SharedKeys.v10242, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove127), (EN.Certificate.SharedKeys.v10838, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove87), (EN.Certificate.SharedKeys.v10496, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11321, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v13688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v12701, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove121), (EN.Certificate.SharedKeys.v13296, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove104), (EN.Certificate.SharedKeys.v13697, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove126), (EN.Certificate.SharedKeys.v14217, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove91), (EN.Certificate.SharedKeys.v14746, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14982, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v15220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15382, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4439313) 67108864, #[(⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02962, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove67), (EN.Certificate.SharedKeys.v08700, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove68), (EN.Certificate.SharedKeys.v10100, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove125), (EN.Certificate.SharedKeys.v10496, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove70), (EN.Certificate.SharedKeys.v11321, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove71), (EN.Certificate.SharedKeys.v12686, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove72), (EN.Certificate.SharedKeys.v13254, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove108), (EN.Certificate.SharedKeys.v13688, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove118), (EN.Certificate.SharedKeys.v14184, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove75), (EN.Certificate.SharedKeys.v13517, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove76), (EN.Certificate.SharedKeys.v14630, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove124), (EN.Certificate.SharedKeys.v14746, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove78), (EN.Certificate.SharedKeys.v14982, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove79), (EN.Certificate.SharedKeys.v14835, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove80), (EN.Certificate.SharedKeys.v15029, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove105), (EN.Certificate.SharedKeys.v15220, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove82), (EN.Certificate.SharedKeys.v15382, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove83)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1612019) 16777216, #[(⟨6, 1781, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08879, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove0), (EN.Certificate.SharedKeys.v17818, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove1), (EN.Certificate.SharedKeys.v19597, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove2), (EN.Certificate.SharedKeys.v19649, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove3), (EN.Certificate.SharedKeys.v20989, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove4), (EN.Certificate.SharedKeys.v22797, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove5), (EN.Certificate.SharedKeys.v26830, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove6), (EN.Certificate.SharedKeys.v26888, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove7), (EN.Certificate.SharedKeys.v30817, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove8), (EN.Certificate.SharedKeys.v22994, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove9), (EN.Certificate.SharedKeys.v27042, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove123), (EN.Certificate.SharedKeys.v27109, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove11), (EN.Certificate.SharedKeys.v31078, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove12), (EN.Certificate.SharedKeys.v30566, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove13), (EN.Certificate.SharedKeys.v36853, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove14), (EN.Certificate.SharedKeys.v36899, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove15), (EN.Certificate.SharedKeys.v37974, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove16), (EN.Certificate.SharedKeys.v32107, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove17), (EN.Certificate.SharedKeys.v32304, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove18), (EN.Certificate.SharedKeys.v32667, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove19), (EN.Certificate.SharedKeys.v33271, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove20), (EN.Certificate.SharedKeys.v38171, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove100), (EN.Certificate.SharedKeys.v38210, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove22), (EN.Certificate.SharedKeys.v38738, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove23), (EN.Certificate.SharedKeys.v38785, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove24), (EN.Certificate.SharedKeys.v38346, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove25), (EN.Certificate.SharedKeys.v38872, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove26), (EN.Certificate.SharedKeys.v38953, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove27), (EN.Certificate.SharedKeys.v39118, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove28), (EN.Certificate.SharedKeys.v39262, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove29), (EN.Certificate.SharedKeys.v39431, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove30), (EN.Certificate.SharedKeys.v39600, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove31), (EN.Certificate.SharedKeys.v39796, EN.Certificate.ReplayDegreeMaskMoves.Rows10560.maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows10672
end
