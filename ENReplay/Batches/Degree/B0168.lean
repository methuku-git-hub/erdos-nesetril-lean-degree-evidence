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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10752
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783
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
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-109181) 33554432, #[(⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03400, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12117, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13270, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13270, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14571, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v13838, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v14918, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15318, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14047, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15373, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15463, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15585, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-168157) 8388608, #[(⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17824, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19661, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19661, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20996, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22852, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26906, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26906, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23077, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31096, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30669, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32562, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32790, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32790, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33890, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38192, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38761, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v38761, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39809, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38405, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39046, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39046, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39862, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40315, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-957919) 67108864, #[(⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08919, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove50), (EN.Certificate.SharedKeys.v18562, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19661, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20394, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v20996, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26460, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26906, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28969, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30940, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31096, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28724, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32790, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29954, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33890, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37143, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38761, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37521, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39809, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38955, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39046, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39862, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40051, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40239, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40315, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-957919) 67108864, #[(⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-464547) 67108864, #[(⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08918, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22506, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22852, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26460, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26906, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26460, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26906, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28969, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30333, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30669, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37018, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38192, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37143, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38761, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37143, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38761, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37521, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39809, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v39917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40051, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40051, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40239, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40315, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (165219) 8388608, #[(⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22579, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23077, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27119, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30940, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31096, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30333, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30669, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38354, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38405, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38955, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39046, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38955, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39046, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39862, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40051, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40051, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40239, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40315, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2380061) 67108864, #[(⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08916, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28111, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32562, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28724, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32790, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28724, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32790, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29954, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33890, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37018, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38192, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37143, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38761, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37143, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38761, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37521, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39809, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38354, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38405, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38955, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39046, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38955, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39046, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39862, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40051, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40051, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40239, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40315, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-600301) 33554432, #[(⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03452, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10771, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v10882, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove83), (EN.Certificate.SharedKeys.v11677, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13400, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove85), (EN.Certificate.SharedKeys.v14154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14265, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14457, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13845, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15062, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15349, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15606, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-329489) 16777216, #[(⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03461, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10771, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v11677, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v11721, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14457, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13284, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14584, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v14932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15349, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15606, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-540543) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03456, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06990, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove94), (EN.Certificate.SharedKeys.v08194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10882, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove83), (EN.Certificate.SharedKeys.v11677, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11721, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14265, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14457, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13379, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14584, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v15062, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15349, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15110, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-342353) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03451, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08991, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (EN.Certificate.SharedKeys.v10814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v10907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11721, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v13400, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove85), (EN.Certificate.SharedKeys.v14154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14265, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14457, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15110, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15606, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-222619) 16777216, #[(⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03450, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12128, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13284, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13379, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14584, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v13845, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15062, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15349, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v13928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15110, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15433, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15606, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15673, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (40891) 8388608, #[(⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19662, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19672, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20997, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22844, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26918, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23078, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27121, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27132, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31098, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32566, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32795, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33896, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38193, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38762, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v38767, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38406, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39047, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39863, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39979, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40316, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1153495) 67108864, #[(⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18563, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19662, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20397, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v20997, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26460, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28973, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27121, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30941, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31098, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28729, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32795, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29959, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33896, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37146, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38762, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37525, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38956, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39047, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39863, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40052, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40240, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40316, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-679883) 33554432, #[(⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18598, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (EN.Certificate.SharedKeys.v19672, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20397, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v20997, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26467, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26918, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28973, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26785, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27132, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30941, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31098, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28759, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29959, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33896, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37180, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38767, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37525, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38967, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39863, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40060, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40240, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40316, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (134375) 33554432, #[(⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22501, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22844, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26460, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26467, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26918, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28973, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30325, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37021, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38193, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37146, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38762, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37180, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38767, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37525, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v39918, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39979, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40052, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40060, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40240, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40316, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1231435) 67108864, #[(⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08923, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22580, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23078, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27121, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26785, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27132, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30941, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31098, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30325, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30660, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38355, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38406, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38956, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39047, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38967, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39863, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39918, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39979, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40052, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40060, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40240, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40316, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-346447) 16777216, #[(⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28116, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32566, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28729, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32795, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28759, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29959, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33896, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37021, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38193, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37146, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38762, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37180, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38767, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37525, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38355, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38406, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38956, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39047, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38967, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39863, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39918, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39979, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40052, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40060, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40240, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40316, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-422019) 67108864, #[(⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19664, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19674, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20998, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22854, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26909, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23080, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27133, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36912, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32565, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32794, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33895, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v38768, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38407, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39048, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39059, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39864, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40166, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40317, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-894305) 67108864, #[(⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08933, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18564, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19664, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20398, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v20998, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26461, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26909, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28974, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36819, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36912, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28727, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32794, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29958, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33895, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37147, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37526, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38957, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39048, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39864, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40053, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40241, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40317, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-109985) 33554432, #[(⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18599, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (EN.Certificate.SharedKeys.v19674, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20398, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v20998, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26468, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28974, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26786, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27133, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28757, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29958, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33895, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37181, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38768, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37526, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39059, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39864, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40166, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40241, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40317, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (223809) 67108864, #[(⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22507, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22854, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26461, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26909, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26468, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28974, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30334, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36819, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36912, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37022, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37147, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37181, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38768, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37526, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v39919, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40053, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40166, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40241, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40317, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-234417) 16777216, #[(⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22581, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23080, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26786, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27133, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31099, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30334, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30671, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36819, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36912, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38356, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38407, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38957, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39048, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39059, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39864, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39919, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40053, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40166, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40241, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40317, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (201177) 67108864, #[(⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08929, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28114, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32565, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28727, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32794, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28757, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29958, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33895, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37022, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38194, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37147, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37181, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38768, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37526, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38356, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38407, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38957, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39048, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39059, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39864, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39919, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40053, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40166, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40241, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40317, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-18009) 2097152, #[(⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03295, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08941, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10736, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove100), (EN.Certificate.SharedKeys.v10763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (EN.Certificate.SharedKeys.v11614, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13398, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14080, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14406, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14890, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove103), (EN.Certificate.SharedKeys.v14917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15430, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-488815) 33554432, #[(⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06821, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08144, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10736, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove100), (EN.Certificate.SharedKeys.v11614, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10741, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14406, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13198, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14545, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v14890, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove103), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-806097) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03299, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06840, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove94), (EN.Certificate.SharedKeys.v08144, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (EN.Certificate.SharedKeys.v11614, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10769, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14080, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14406, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13223, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14545, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v14917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-503299) 33554432, #[(⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03294, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v09037, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (EN.Certificate.SharedKeys.v10741, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (EN.Certificate.SharedKeys.v10769, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v13398, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14080, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14406, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v14033, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v14928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15430, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-407559) 67108864, #[(⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03293, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13198, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13223, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14545, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v13880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14890, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove103), (EN.Certificate.SharedKeys.v14917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15268, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14033, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v14928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15273, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15430, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15523, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15712, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (264265) 67108864, #[(⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08941, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19665, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19675, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20999, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22858, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30831, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23084, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27123, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27134, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30678, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32553, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32779, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33878, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38197, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38748, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v38752, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove108), (EN.Certificate.SharedKeys.v39802, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38410, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39052, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39063, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39869, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40159, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40167, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40318, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3529) 2097152, #[(⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08940, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18558, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19665, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20386, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v20999, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26462, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30831, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26778, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27123, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30943, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28710, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29943, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33878, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37128, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38748, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37512, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39802, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38961, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39052, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39869, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40159, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40242, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40318, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-13265) 16777216, #[(⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08939, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18571, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (EN.Certificate.SharedKeys.v19675, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20386, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v20999, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26469, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30831, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26788, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27134, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30943, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28714, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32779, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29943, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33878, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37132, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38752, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove108), (EN.Certificate.SharedKeys.v37512, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39802, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38972, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39063, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39869, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40062, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40167, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40242, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40318, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-21535) 2097152, #[(⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08938, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22511, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22858, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26462, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26910, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26469, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30831, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30341, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30678, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37010, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38197, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37128, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38748, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37132, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38752, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove108), (EN.Certificate.SharedKeys.v37512, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39802, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v39920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40159, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40062, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40167, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40242, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40318, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (8833) 33554432, #[(⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08937, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22585, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23084, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26778, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27123, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26788, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27134, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30943, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31100, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30341, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30678, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38359, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38410, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38961, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39052, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38972, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39063, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39869, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40159, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40062, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40167, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40242, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40318, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-656837) 33554432, #[(⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08936, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28102, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32553, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28710, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28714, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32779, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29943, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33878, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37010, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38197, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37128, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38748, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37132, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38752, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove108), (EN.Certificate.SharedKeys.v37512, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39802, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38359, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38410, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38961, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39052, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38972, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39063, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39869, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40159, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40062, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40167, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40242, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40318, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (78851) 33554432, #[(⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03361, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08948, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (EN.Certificate.SharedKeys.v10743, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v10881, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11646, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v13423, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14112, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14251, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14428, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13887, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15311, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15460, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15573, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15746, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-48973) 33554432, #[(⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03369, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06865, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10741, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v11645, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10743, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v11646, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14112, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14428, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13242, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14564, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15311, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15573, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15746, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (72185) 67108864, #[(⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03365, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06976, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove94), (EN.Certificate.SharedKeys.v08165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (EN.Certificate.SharedKeys.v11645, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10881, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11646, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14251, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14428, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13372, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14564, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v15058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15311, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15746, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-148735) 67108864, #[(⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03362, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10741, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v10880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (EN.Certificate.SharedKeys.v11645, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13423, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14112, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14251, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14428, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13883, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15460, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15573, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15746, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-98579) 16777216, #[(⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03360, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12110, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13242, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13372, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14564, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v13883, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v13887, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15061, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15311, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15460, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15573, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15746, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (3119) 16777216, #[(⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08948, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19666, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19679, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v21000, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22855, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23085, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27126, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27139, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30672, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32560, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32788, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33888, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38198, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38762, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v38774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38412, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39871, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40160, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40319, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-164725) 33554432, #[(⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08947, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18559, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19666, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20392, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21000, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26462, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28966, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26779, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27126, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28721, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32788, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29952, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33888, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37141, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38762, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37519, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38963, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39871, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40055, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40160, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40243, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40319, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-478563) 67108864, #[(⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08946, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18600, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (EN.Certificate.SharedKeys.v19679, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20392, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21000, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26473, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28966, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26793, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27139, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28755, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29952, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33888, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37519, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38976, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39871, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40065, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40243, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40319, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (110921) 67108864, #[(⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22508, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22855, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26462, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26911, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26473, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28966, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30335, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30672, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37016, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38198, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37141, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38762, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37519, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v39921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40055, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40160, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40065, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40243, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40319, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-45895) 2097152, #[(⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08944, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22586, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23085, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26779, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27126, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26793, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27139, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30335, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30672, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38361, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38412, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38963, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38976, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39871, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40055, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40160, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40065, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40243, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40319, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (38427) 67108864, #[(⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08943, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28109, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32560, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28721, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32788, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28755, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29952, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33888, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37016, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38198, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37141, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38762, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37519, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39810, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38361, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38412, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38963, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38976, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39871, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39921, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40055, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40160, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40065, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40243, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40319, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-291895) 33554432, #[(⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03381, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08955, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10750, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v10888, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (EN.Certificate.SharedKeys.v11652, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13430, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14126, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14258, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14434, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13859, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14897, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15579, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15648, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15752, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-208021) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03390, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06872, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10750, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v11652, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10802, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v11696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14126, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14434, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14560, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove111), (EN.Certificate.SharedKeys.v14897, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15579, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15752, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-28295) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03385, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove94), (EN.Certificate.SharedKeys.v08172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10888, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (EN.Certificate.SharedKeys.v11652, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10901, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14258, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14434, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13334, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14560, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove111), (EN.Certificate.SharedKeys.v15054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15077, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15648, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15752, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-268915) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03380, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v09058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (EN.Certificate.SharedKeys.v10802, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v10901, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v13430, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14126, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14258, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14434, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13994, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15077, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15579, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15648, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15752, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-220553) 33554432, #[(⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03379, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12045, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13334, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14560, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove111), (EN.Certificate.SharedKeys.v13859, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14897, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15054, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v13994, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15077, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15467, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15579, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15648, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15752, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (62251) 16777216, #[(⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08955, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19667, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19680, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v21001, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22859, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23081, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27124, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27138, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31102, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36915, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32561, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32789, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33889, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38199, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v38775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38411, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39053, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39066, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39870, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40161, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40171, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40320, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-647183) 67108864, #[(⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08954, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18560, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19667, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20393, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21001, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26463, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26777, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27124, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30944, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31102, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36915, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28723, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32789, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29953, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33889, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37142, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37520, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38962, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39053, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39870, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40056, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40161, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40244, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40320, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-437121) 67108864, #[(⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08953, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18601, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (EN.Certificate.SharedKeys.v19680, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20393, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21001, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26474, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27138, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30944, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31102, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28756, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29953, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33889, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37179, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37520, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38975, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39066, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39870, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40066, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40171, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40244, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40320, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (248233) 67108864, #[(⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08952, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22512, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22859, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26463, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26474, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30338, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36915, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37017, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38199, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37142, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37179, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37520, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v39922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40056, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40161, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40066, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40171, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40244, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40320, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (163585) 67108864, #[(⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08951, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22582, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23081, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26777, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27124, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27138, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30944, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31102, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30338, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30675, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36915, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38360, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38411, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38962, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39053, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38975, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39066, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39870, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40056, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40161, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40066, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40171, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40244, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40320, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-52737) 8388608, #[(⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08950, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28110, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32561, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28723, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32789, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28756, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32826, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29953, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33889, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37017, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38199, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37142, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37179, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37520, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39811, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38360, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38411, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38962, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39053, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38975, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39066, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39870, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40056, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40161, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40066, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40171, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40244, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40320, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1351153) 33554432, #[(⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03414, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08962, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove112), (EN.Certificate.SharedKeys.v10809, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (EN.Certificate.SharedKeys.v10785, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove113), (EN.Certificate.SharedKeys.v11664, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove114), (EN.Certificate.SharedKeys.v13435, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14139, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14140, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove115), (EN.Certificate.SharedKeys.v14445, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13894, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove116), (EN.Certificate.SharedKeys.v15024, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v14946, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove117), (EN.Certificate.SharedKeys.v15335, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove118), (EN.Certificate.SharedKeys.v15473, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15591, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15592, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove119), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4038711) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03418, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06893, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove120), (EN.Certificate.SharedKeys.v08182, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10808, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (EN.Certificate.SharedKeys.v11663, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10785, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove113), (EN.Certificate.SharedKeys.v11664, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove114), (EN.Certificate.SharedKeys.v14140, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove115), (EN.Certificate.SharedKeys.v14445, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13277, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove121), (EN.Certificate.SharedKeys.v14578, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v15022, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15332, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14946, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove117), (EN.Certificate.SharedKeys.v15335, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove118), (EN.Certificate.SharedKeys.v15592, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove119), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1307689) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03419, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove122), (EN.Certificate.SharedKeys.v06892, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08182, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v11663, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10809, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (EN.Certificate.SharedKeys.v11664, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove114), (EN.Certificate.SharedKeys.v14139, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14445, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13276, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14578, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v14942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15332, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15024, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v15335, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove118), (EN.Certificate.SharedKeys.v15591, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-689171) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03415, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08959, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v10808, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (EN.Certificate.SharedKeys.v11663, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13435, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14139, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14140, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove115), (EN.Certificate.SharedKeys.v14445, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13890, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15022, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15332, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15473, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15591, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15592, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove119), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1089675) 67108864, #[(⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03413, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12122, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13276, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13277, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove121), (EN.Certificate.SharedKeys.v14578, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v13890, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15022, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15332, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v13894, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove116), (EN.Certificate.SharedKeys.v15024, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v14946, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove117), (EN.Certificate.SharedKeys.v15335, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove118), (EN.Certificate.SharedKeys.v15473, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15591, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15592, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove119), (EN.Certificate.SharedKeys.v15763, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-724193) 33554432, #[(⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08962, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19669, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19676, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v21002, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22856, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23086, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27128, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27137, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31106, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30673, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36916, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32563, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32809, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33892, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38200, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38764, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v38772, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39813, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38414, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39056, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39065, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39873, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40321, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1014877) 67108864, #[(⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08961, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18565, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19669, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20395, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21002, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26464, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28970, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27128, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30947, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31106, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36822, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36916, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37933, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28725, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29956, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33892, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37144, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38764, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37523, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39813, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38965, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39056, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39836, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39873, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40057, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40245, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40321, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10800
end
