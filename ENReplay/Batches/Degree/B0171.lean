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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10944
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P021

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-267999) 33554432, #[(⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09053, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v18576, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove1), (EN.Certificate.SharedKeys.v19711, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v20399, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26481, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v28976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26824, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27186, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v30971, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v36842, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36951, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38004, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28730, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32807, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v29970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37529, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39851, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove27), (EN.Certificate.SharedKeys.v39888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove28), (EN.Certificate.SharedKeys.v40085, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40335, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-537225) 67108864, #[(⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09052, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v18609, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove33), (EN.Certificate.SharedKeys.v19723, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove34), (EN.Certificate.SharedKeys.v20399, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove35), (EN.Certificate.SharedKeys.v26977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26838, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27193, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30971, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v36856, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove39), (EN.Certificate.SharedKeys.v36958, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38004, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28760, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32831, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37184, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37529, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39031, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39122, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39851, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove27), (EN.Certificate.SharedKeys.v39888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove28), (EN.Certificate.SharedKeys.v40092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40197, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40335, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-910159) 67108864, #[(⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09051, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22505, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove49), (EN.Certificate.SharedKeys.v22872, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26481, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove35), (EN.Certificate.SharedKeys.v26977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28976, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v30348, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30692, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36842, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36951, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36856, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove39), (EN.Certificate.SharedKeys.v36958, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38004, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v37015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove53), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37184, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37529, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v39998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40085, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40197, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40335, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-541323) 67108864, #[(⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09050, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22610, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove57), (EN.Certificate.SharedKeys.v23116, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove58), (EN.Certificate.SharedKeys.v26824, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27186, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v26838, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27193, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30971, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v30348, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30692, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36842, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36951, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36856, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove39), (EN.Certificate.SharedKeys.v36958, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38004, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38444, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39031, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39122, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39851, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove27), (EN.Certificate.SharedKeys.v39888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove28), (EN.Certificate.SharedKeys.v39937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v39998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40085, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40197, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40335, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1266195) 67108864, #[(⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09049, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v28117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove61), (EN.Certificate.SharedKeys.v32568, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v28730, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32807, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v28760, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32831, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29970, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33908, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37015, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove53), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37184, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37529, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38444, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39031, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39122, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39851, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove27), (EN.Certificate.SharedKeys.v39888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove28), (EN.Certificate.SharedKeys.v39937, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v39998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40085, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40092, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40197, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40259, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40335, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-113607) 4194304, #[(⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03377, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v09061, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove64), (EN.Certificate.SharedKeys.v10804, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove65), (EN.Certificate.SharedKeys.v10902, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove66), (EN.Certificate.SharedKeys.v11697, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v13429, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove68), (EN.Certificate.SharedKeys.v14125, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14257, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14433, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove72), (EN.Certificate.SharedKeys.v14972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove73), (EN.Certificate.SharedKeys.v15080, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove74), (EN.Certificate.SharedKeys.v15368, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15466, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15578, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15647, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15751, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-699261) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03389, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v06871, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove80), (EN.Certificate.SharedKeys.v08171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove81), (EN.Certificate.SharedKeys.v10748, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v11651, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v10804, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove65), (EN.Certificate.SharedKeys.v11697, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v14125, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14433, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13153, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v14559, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove85), (EN.Certificate.SharedKeys.v14893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v15301, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v14972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove73), (EN.Certificate.SharedKeys.v15368, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15578, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15751, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-338049) 8388608, #[(⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03384, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v06982, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove88), (EN.Certificate.SharedKeys.v08171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove81), (EN.Certificate.SharedKeys.v10887, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove89), (EN.Certificate.SharedKeys.v11651, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v10902, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove66), (EN.Certificate.SharedKeys.v11697, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v14257, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14433, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13333, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove90), (EN.Certificate.SharedKeys.v14559, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove85), (EN.Certificate.SharedKeys.v15051, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove91), (EN.Certificate.SharedKeys.v15301, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15080, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove74), (EN.Certificate.SharedKeys.v15368, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15647, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15751, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-934787) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03380, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v08952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove92), (EN.Certificate.SharedKeys.v10748, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v10887, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove89), (EN.Certificate.SharedKeys.v11651, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v13429, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove68), (EN.Certificate.SharedKeys.v14125, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14257, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14433, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13855, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v15051, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove91), (EN.Certificate.SharedKeys.v15301, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15466, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15578, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15647, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15751, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-308287) 16777216, #[(⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03376, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v12044, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove94), (EN.Certificate.SharedKeys.v13153, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v13333, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove90), (EN.Certificate.SharedKeys.v14559, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove85), (EN.Certificate.SharedKeys.v13855, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14893, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v15051, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove91), (EN.Certificate.SharedKeys.v15301, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v13998, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove72), (EN.Certificate.SharedKeys.v14972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove73), (EN.Certificate.SharedKeys.v15080, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove74), (EN.Certificate.SharedKeys.v15368, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15466, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15578, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15647, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15751, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-641465) 67108864, #[(⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09061, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v17846, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove95), (EN.Certificate.SharedKeys.v19712, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v19724, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove34), (EN.Certificate.SharedKeys.v21020, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v22876, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26964, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v30856, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v23109, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove58), (EN.Certificate.SharedKeys.v27177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v27191, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v31142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v30695, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36959, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v38005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v32569, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v33909, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v39816, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38441, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39121, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40336, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-172367) 67108864, #[(⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09060, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v18577, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove1), (EN.Certificate.SharedKeys.v19712, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v20400, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21020, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26483, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26964, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v28978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30856, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26813, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v30966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v36843, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v37967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28732, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v29971, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33909, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37530, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39816, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39852, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40336, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-258567) 67108864, #[(⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09059, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v18610, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove33), (EN.Certificate.SharedKeys.v19724, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove34), (EN.Certificate.SharedKeys.v20400, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21020, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove35), (EN.Certificate.SharedKeys.v26978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30856, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26835, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27191, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v36857, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove39), (EN.Certificate.SharedKeys.v36959, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29971, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33909, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37185, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37530, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39816, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39030, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39121, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39852, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40336, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-102307) 67108864, #[(⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09058, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22512, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove49), (EN.Certificate.SharedKeys.v22876, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26483, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26964, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove35), (EN.Certificate.SharedKeys.v26978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30856, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v30351, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30695, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36843, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36857, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove39), (EN.Certificate.SharedKeys.v36959, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v37017, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove53), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37185, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37530, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39816, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40336, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-296687) 67108864, #[(⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09057, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22603, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove57), (EN.Certificate.SharedKeys.v23109, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove58), (EN.Certificate.SharedKeys.v26813, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v26835, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27191, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31142, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v30351, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30695, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36843, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36952, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36857, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove39), (EN.Certificate.SharedKeys.v36959, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v38390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38441, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39030, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39121, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39852, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40336, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-568861) 33554432, #[(⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09056, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v28118, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove61), (EN.Certificate.SharedKeys.v32569, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v28732, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29971, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33909, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37017, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove53), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37185, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38791, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37530, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39816, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38390, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38441, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39114, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39030, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39121, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39852, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39889, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v39938, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v39999, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40093, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40198, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40260, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40336, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1518851) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03398, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v09067, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove64), (EN.Certificate.SharedKeys.v10815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove98), (EN.Certificate.SharedKeys.v10815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove66), (EN.Certificate.SharedKeys.v11704, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v13424, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove99), (EN.Certificate.SharedKeys.v14132, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14132, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14439, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v14050, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove72), (EN.Certificate.SharedKeys.v15037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove100), (EN.Certificate.SharedKeys.v15037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove74), (EN.Certificate.SharedKeys.v15374, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove101), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15757, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-87473) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03405, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove102), (EN.Certificate.SharedKeys.v06885, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove80), (EN.Certificate.SharedKeys.v08177, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove81), (EN.Certificate.SharedKeys.v10762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v11657, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v10815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove98), (EN.Certificate.SharedKeys.v11704, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v14132, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14439, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13269, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v14569, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove85), (EN.Certificate.SharedKeys.v14914, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v15315, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove100), (EN.Certificate.SharedKeys.v15374, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15757, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-87473) 67108864, #[(⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-58015) 4194304, #[(⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03401, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v08918, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove92), (EN.Certificate.SharedKeys.v10762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v10762, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove103), (EN.Certificate.SharedKeys.v11657, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v13424, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove99), (EN.Certificate.SharedKeys.v14132, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14132, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14439, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13835, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14914, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v14914, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove104), (EN.Certificate.SharedKeys.v15315, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove101), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15757, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (251853) 33554432, #[(⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03397, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v12116, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove94), (EN.Certificate.SharedKeys.v13269, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v13269, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove90), (EN.Certificate.SharedKeys.v14569, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove85), (EN.Certificate.SharedKeys.v13835, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14914, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v14914, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove104), (EN.Certificate.SharedKeys.v15315, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v14050, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove72), (EN.Certificate.SharedKeys.v15037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove100), (EN.Certificate.SharedKeys.v15037, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove74), (EN.Certificate.SharedKeys.v15374, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15462, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove101), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15757, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-66443) 2097152, #[(⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09067, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v17847, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove95), (EN.Certificate.SharedKeys.v19714, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v19714, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove34), (EN.Certificate.SharedKeys.v21021, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v22873, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26965, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26965, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v30857, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v23117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove58), (EN.Certificate.SharedKeys.v27188, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v27188, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v31147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v30693, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v38006, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v32570, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v33910, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v38229, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v39817, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39890, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove28), (EN.Certificate.SharedKeys.v40000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40337, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-905481) 67108864, #[(⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09066, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove105), (EN.Certificate.SharedKeys.v18582, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove1), (EN.Certificate.SharedKeys.v19714, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v20401, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21021, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26485, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26965, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v28979, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30857, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26828, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27188, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v30972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v36846, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v37968, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38006, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28734, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v29972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33910, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37531, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39817, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove27), (EN.Certificate.SharedKeys.v39890, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove28), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40261, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40337, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-905481) 67108864, #[(⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (94629) 67108864, #[(⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09065, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22506, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove49), (EN.Certificate.SharedKeys.v22873, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26485, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26965, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26485, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove106), (EN.Certificate.SharedKeys.v26965, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28979, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30857, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v30349, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30693, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36846, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36846, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove107), (EN.Certificate.SharedKeys.v36953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37968, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38006, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v37018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove53), (EN.Certificate.SharedKeys.v38229, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37531, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39817, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39939, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40261, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40337, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-28377) 2097152, #[(⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09064, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22611, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove57), (EN.Certificate.SharedKeys.v23117, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove58), (EN.Certificate.SharedKeys.v26828, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27188, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v26828, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27188, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31147, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v30349, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30693, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36846, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36846, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove107), (EN.Certificate.SharedKeys.v36953, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37968, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38006, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v38394, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove27), (EN.Certificate.SharedKeys.v39890, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove28), (EN.Certificate.SharedKeys.v39939, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40261, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40337, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-735567) 33554432, #[(⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09063, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v28119, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove61), (EN.Certificate.SharedKeys.v32570, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v28734, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v28734, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33910, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37018, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove53), (EN.Certificate.SharedKeys.v38229, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37163, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38778, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37531, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39817, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38394, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38445, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39028, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39119, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove27), (EN.Certificate.SharedKeys.v39890, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove28), (EN.Certificate.SharedKeys.v39939, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40261, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40337, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3963317) 67108864, #[(⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03427, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v09074, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove64), (EN.Certificate.SharedKeys.v10822, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove98), (EN.Certificate.SharedKeys.v10863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove108), (EN.Certificate.SharedKeys.v11715, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v13439, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove68), (EN.Certificate.SharedKeys.v14146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14218, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v14005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove109), (EN.Certificate.SharedKeys.v15030, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove100), (EN.Certificate.SharedKeys.v15007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove110), (EN.Certificate.SharedKeys.v15379, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15476, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15616, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15768, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (261845) 33554432, #[(⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03439, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v06899, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove80), (EN.Certificate.SharedKeys.v08187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove81), (EN.Certificate.SharedKeys.v10790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v11669, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v10822, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove98), (EN.Certificate.SharedKeys.v11715, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v14146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13255, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v14574, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove85), (EN.Certificate.SharedKeys.v14935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v15325, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15030, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove100), (EN.Certificate.SharedKeys.v15379, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15768, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-411051) 67108864, #[(⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03434, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v06925, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove88), (EN.Certificate.SharedKeys.v08187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove81), (EN.Certificate.SharedKeys.v10840, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove103), (EN.Certificate.SharedKeys.v11669, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v10863, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove108), (EN.Certificate.SharedKeys.v11715, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v14218, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove90), (EN.Certificate.SharedKeys.v14574, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove85), (EN.Certificate.SharedKeys.v14975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove104), (EN.Certificate.SharedKeys.v15325, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove110), (EN.Certificate.SharedKeys.v15379, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15616, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15768, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-208673) 67108864, #[(⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03430, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v08966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove92), (EN.Certificate.SharedKeys.v10790, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v10840, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove103), (EN.Certificate.SharedKeys.v11669, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v13439, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove68), (EN.Certificate.SharedKeys.v14146, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14218, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14449, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13862, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v14975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove104), (EN.Certificate.SharedKeys.v15325, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15476, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15616, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15768, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1231387) 33554432, #[(⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03426, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v12051, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove111), (EN.Certificate.SharedKeys.v13255, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v13178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove90), (EN.Certificate.SharedKeys.v14574, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove85), (EN.Certificate.SharedKeys.v13862, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14935, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v14975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove104), (EN.Certificate.SharedKeys.v15325, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v14005, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove109), (EN.Certificate.SharedKeys.v15030, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove100), (EN.Certificate.SharedKeys.v15007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove110), (EN.Certificate.SharedKeys.v15379, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove75), (EN.Certificate.SharedKeys.v15476, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15598, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15616, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15768, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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

end EN.Certificate.ReplayDegreeRows.Rows10960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-200039) 33554432, #[(⟨6, 1783, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09074, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v17848, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove95), (EN.Certificate.SharedKeys.v19715, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v19718, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove34), (EN.Certificate.SharedKeys.v21023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v22877, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v30859, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v23110, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove112), (EN.Certificate.SharedKeys.v27187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v27179, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v31144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove113), (EN.Certificate.SharedKeys.v30696, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36956, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v38007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v32571, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v32811, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v32818, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v33911, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v38230, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v38779, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v38785, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v39818, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38443, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove114), (EN.Certificate.SharedKeys.v39118, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39116, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove115), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40338, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-88783) 8388608, #[(⟨6, 1783, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09073, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v18583, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove1), (EN.Certificate.SharedKeys.v19715, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v20402, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26487, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v28981, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30859, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26826, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v30969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove116), (EN.Certificate.SharedKeys.v31144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove113), (EN.Certificate.SharedKeys.v36848, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v37969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28735, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32811, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v29973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33911, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37164, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38779, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37532, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39818, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39118, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove117), (EN.Certificate.SharedKeys.v39891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove115), (EN.Certificate.SharedKeys.v40088, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40262, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40338, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-682599) 67108864, #[(⟨6, 1783, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09072, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v18589, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove33), (EN.Certificate.SharedKeys.v19718, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove34), (EN.Certificate.SharedKeys.v20402, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21023, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26490, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove106), (EN.Certificate.SharedKeys.v26974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28981, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30859, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26817, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27179, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove116), (EN.Certificate.SharedKeys.v31144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove113), (EN.Certificate.SharedKeys.v36852, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove107), (EN.Certificate.SharedKeys.v36956, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28749, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32818, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33911, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38785, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37532, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39818, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39025, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39116, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove117), (EN.Certificate.SharedKeys.v39891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove115), (EN.Certificate.SharedKeys.v40090, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40262, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40338, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-748139) 67108864, #[(⟨6, 1783, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09071, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22513, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove49), (EN.Certificate.SharedKeys.v22877, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26487, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26966, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26490, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove106), (EN.Certificate.SharedKeys.v26974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28981, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30859, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v30352, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30696, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36848, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36852, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove107), (EN.Certificate.SharedKeys.v36956, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v37020, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove53), (EN.Certificate.SharedKeys.v38230, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37164, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38779, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38785, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37532, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39818, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40088, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40090, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40262, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40338, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-40685) 8388608, #[(⟨6, 1783, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09070, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22604, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove118), (EN.Certificate.SharedKeys.v23110, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove112), (EN.Certificate.SharedKeys.v26826, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27187, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v26817, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27179, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove116), (EN.Certificate.SharedKeys.v31144, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove113), (EN.Certificate.SharedKeys.v30352, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30696, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36848, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36954, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36852, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove107), (EN.Certificate.SharedKeys.v36956, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37969, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v38392, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove119), (EN.Certificate.SharedKeys.v38443, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove114), (EN.Certificate.SharedKeys.v39027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39118, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39025, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39116, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove117), (EN.Certificate.SharedKeys.v39891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove115), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40088, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40090, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40262, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40338, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3622569) 67108864, #[(⟨6, 1783, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09069, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v28120, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove61), (EN.Certificate.SharedKeys.v32571, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v28735, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32811, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v28749, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32818, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33911, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37020, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove53), (EN.Certificate.SharedKeys.v38230, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37164, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38779, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37171, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38785, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37532, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39818, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38392, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove119), (EN.Certificate.SharedKeys.v38443, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove114), (EN.Certificate.SharedKeys.v39027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39118, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39025, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39116, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove117), (EN.Certificate.SharedKeys.v39891, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove115), (EN.Certificate.SharedKeys.v39940, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40001, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40088, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40090, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40262, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40338, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-247355) 33554432, #[(⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03469, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v09081, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove64), (EN.Certificate.SharedKeys.v10830, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove65), (EN.Certificate.SharedKeys.v10921, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove66), (EN.Certificate.SharedKeys.v11735, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v13446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove68), (EN.Certificate.SharedKeys.v14212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14285, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13971, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove72), (EN.Certificate.SharedKeys.v14960, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove73), (EN.Certificate.SharedKeys.v15073, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove74), (EN.Certificate.SharedKeys.v15363, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove120), (EN.Certificate.SharedKeys.v15487, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15611, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15679, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15781, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-143557) 33554432, #[(⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03477, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v06913, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove80), (EN.Certificate.SharedKeys.v08200, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove81), (EN.Certificate.SharedKeys.v10828, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v11734, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v10830, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove65), (EN.Certificate.SharedKeys.v11735, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v14212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v14554, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove121), (EN.Certificate.SharedKeys.v14956, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v14960, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove73), (EN.Certificate.SharedKeys.v15363, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove120), (EN.Certificate.SharedKeys.v15611, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15781, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-110235) 33554432, #[(⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v06996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove88), (EN.Certificate.SharedKeys.v08200, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove81), (EN.Certificate.SharedKeys.v10920, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove89), (EN.Certificate.SharedKeys.v11734, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v10921, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove66), (EN.Certificate.SharedKeys.v11735, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v14285, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13321, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove90), (EN.Certificate.SharedKeys.v14554, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove121), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove91), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15073, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove74), (EN.Certificate.SharedKeys.v15363, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove120), (EN.Certificate.SharedKeys.v15679, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15781, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-70829) 16777216, #[(⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03470, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v09078, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove92), (EN.Certificate.SharedKeys.v10828, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v10920, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove89), (EN.Certificate.SharedKeys.v11734, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v13446, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove68), (EN.Certificate.SharedKeys.v14212, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14285, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14956, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove91), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15487, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15611, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15679, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15781, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-477293) 67108864, #[(⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03468, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v12021, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove94), (EN.Certificate.SharedKeys.v13141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v13321, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove90), (EN.Certificate.SharedKeys.v14554, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove121), (EN.Certificate.SharedKeys.v13967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14956, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v15070, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove91), (EN.Certificate.SharedKeys.v15360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v13971, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove72), (EN.Certificate.SharedKeys.v14960, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove73), (EN.Certificate.SharedKeys.v15073, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove74), (EN.Certificate.SharedKeys.v15363, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove120), (EN.Certificate.SharedKeys.v15487, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15611, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15679, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15781, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-110733) 16777216, #[(⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09081, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v17849, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove95), (EN.Certificate.SharedKeys.v19716, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v19725, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove34), (EN.Certificate.SharedKeys.v21024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v22883, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26980, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v30861, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v23105, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove58), (EN.Certificate.SharedKeys.v27175, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v27190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v30703, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v38008, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v32575, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v32816, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v32837, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v33916, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v38231, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v38784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v38794, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v39821, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38440, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39113, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39120, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v40002, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40339, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-213619) 33554432, #[(⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09080, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v18584, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove1), (EN.Certificate.SharedKeys.v19716, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v20405, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v28992, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30861, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26811, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27175, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v30964, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v36850, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38008, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28747, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32816, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v29977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33916, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37535, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39821, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39022, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39113, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39851, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v40089, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40339, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-127011) 67108864, #[(⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09079, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v18611, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove33), (EN.Certificate.SharedKeys.v19725, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove34), (EN.Certificate.SharedKeys.v20405, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26495, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove35), (EN.Certificate.SharedKeys.v26980, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28992, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30861, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26833, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30964, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove39), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38008, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28765, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32837, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33916, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38794, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37535, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39821, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39029, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39120, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39851, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v40094, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40339, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-108525) 67108864, #[(⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09078, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22520, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove122), (EN.Certificate.SharedKeys.v22883, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26488, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26495, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove35), (EN.Certificate.SharedKeys.v26980, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28992, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30861, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v30359, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30703, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36850, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove39), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38008, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v37025, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove123), (EN.Certificate.SharedKeys.v38231, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38794, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37535, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39821, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40002, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40089, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40094, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40339, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-142823) 33554432, #[(⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09077, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22599, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove57), (EN.Certificate.SharedKeys.v23105, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove58), (EN.Certificate.SharedKeys.v26811, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27175, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v26833, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30964, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v30359, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30703, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36850, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36955, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36859, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove39), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37972, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38008, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v38389, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38440, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39022, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39113, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39029, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39120, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39851, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v39941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40002, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40089, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40094, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40339, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-99321) 8388608, #[(⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09076, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v28124, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove61), (EN.Certificate.SharedKeys.v32575, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v28747, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32816, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v28765, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32837, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33916, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37025, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove123), (EN.Certificate.SharedKeys.v38231, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38784, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37190, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38794, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37535, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39821, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38389, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38440, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39022, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39113, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39029, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39120, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39851, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39888, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v39941, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40002, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40089, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40094, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40263, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40339, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-404569) 16777216, #[(⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03485, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v09087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove64), (EN.Certificate.SharedKeys.v10870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove65), (EN.Certificate.SharedKeys.v10870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove108), (EN.Certificate.SharedKeys.v11741, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v13452, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove68), (EN.Certificate.SharedKeys.v14225, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14225, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove72), (EN.Certificate.SharedKeys.v15000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove73), (EN.Certificate.SharedKeys.v15000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove110), (EN.Certificate.SharedKeys.v15375, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove120), (EN.Certificate.SharedKeys.v15493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1054531) 67108864, #[(⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03489, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove102), (EN.Certificate.SharedKeys.v06932, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove80), (EN.Certificate.SharedKeys.v08211, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove81), (EN.Certificate.SharedKeys.v10868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v11740, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v10870, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove65), (EN.Certificate.SharedKeys.v11741, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove67), (EN.Certificate.SharedKeys.v14225, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v14570, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove121), (EN.Certificate.SharedKeys.v14996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v15372, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove73), (EN.Certificate.SharedKeys.v15375, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove120), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-1054531) 67108864, #[(⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-599139) 67108864, #[(⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03486, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v09085, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove92), (EN.Certificate.SharedKeys.v10868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove82), (EN.Certificate.SharedKeys.v10868, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove103), (EN.Certificate.SharedKeys.v11740, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove83), (EN.Certificate.SharedKeys.v13452, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove68), (EN.Certificate.SharedKeys.v14225, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove69), (EN.Certificate.SharedKeys.v14225, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove70), (EN.Certificate.SharedKeys.v14473, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove71), (EN.Certificate.SharedKeys.v13974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v14996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove104), (EN.Certificate.SharedKeys.v15372, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v15493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-149255) 8388608, #[(⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03484, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove63), (EN.Certificate.SharedKeys.v12027, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove94), (EN.Certificate.SharedKeys.v13166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove84), (EN.Certificate.SharedKeys.v13166, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove90), (EN.Certificate.SharedKeys.v14570, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove121), (EN.Certificate.SharedKeys.v13974, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove93), (EN.Certificate.SharedKeys.v14996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove86), (EN.Certificate.SharedKeys.v14996, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove104), (EN.Certificate.SharedKeys.v15372, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove87), (EN.Certificate.SharedKeys.v13977, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove72), (EN.Certificate.SharedKeys.v15000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove73), (EN.Certificate.SharedKeys.v15000, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove110), (EN.Certificate.SharedKeys.v15375, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove120), (EN.Certificate.SharedKeys.v15493, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove76), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove77), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove78), (EN.Certificate.SharedKeys.v15786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove79)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-374883) 16777216, #[(⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09087, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v17850, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove95), (EN.Certificate.SharedKeys.v19719, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v19719, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove34), (EN.Certificate.SharedKeys.v21025, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v22884, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v30862, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v23106, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove58), (EN.Certificate.SharedKeys.v27178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v27178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v31143, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v30704, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v38009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v32576, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v33917, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v38232, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v39822, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38442, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39890, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v40003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-357489) 33554432, #[(⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09086, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove105), (EN.Certificate.SharedKeys.v18590, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove1), (EN.Certificate.SharedKeys.v19719, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove2), (EN.Certificate.SharedKeys.v20407, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove3), (EN.Certificate.SharedKeys.v21025, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove4), (EN.Certificate.SharedKeys.v26492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v28993, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30862, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v26815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v30967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31143, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v36854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v37973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v28750, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v29978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33917, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37536, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39822, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39890, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40264, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-357489) 33554432, #[(⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-102849) 8388608, #[(⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09085, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22521, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove122), (EN.Certificate.SharedKeys.v22884, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove50), (EN.Certificate.SharedKeys.v26492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove5), (EN.Certificate.SharedKeys.v26975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove6), (EN.Certificate.SharedKeys.v26492, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove106), (EN.Certificate.SharedKeys.v26975, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove36), (EN.Certificate.SharedKeys.v28993, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove7), (EN.Certificate.SharedKeys.v30862, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove8), (EN.Certificate.SharedKeys.v30360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30704, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove107), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v37026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove123), (EN.Certificate.SharedKeys.v38232, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37536, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39822, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v39942, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40264, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (487373) 33554432, #[(⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09084, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v22600, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove57), (EN.Certificate.SharedKeys.v23106, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove58), (EN.Certificate.SharedKeys.v26815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove9), (EN.Certificate.SharedKeys.v27178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove10), (EN.Certificate.SharedKeys.v26815, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove37), (EN.Certificate.SharedKeys.v27178, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove38), (EN.Certificate.SharedKeys.v30967, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove11), (EN.Certificate.SharedKeys.v31143, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove12), (EN.Certificate.SharedKeys.v30360, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove51), (EN.Certificate.SharedKeys.v30704, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove52), (EN.Certificate.SharedKeys.v36854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove13), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove14), (EN.Certificate.SharedKeys.v36854, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove107), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove40), (EN.Certificate.SharedKeys.v37973, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove15), (EN.Certificate.SharedKeys.v38009, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove16), (EN.Certificate.SharedKeys.v38391, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38442, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39890, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v39942, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40264, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-527107) 67108864, #[(⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09083, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove0), (EN.Certificate.SharedKeys.v28125, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove61), (EN.Certificate.SharedKeys.v32576, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove62), (EN.Certificate.SharedKeys.v28750, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove17), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove18), (EN.Certificate.SharedKeys.v28750, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove41), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove42), (EN.Certificate.SharedKeys.v29978, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove19), (EN.Certificate.SharedKeys.v33917, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove20), (EN.Certificate.SharedKeys.v37026, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove123), (EN.Certificate.SharedKeys.v38232, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove54), (EN.Certificate.SharedKeys.v37172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove21), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove22), (EN.Certificate.SharedKeys.v37172, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove43), (EN.Certificate.SharedKeys.v38786, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove44), (EN.Certificate.SharedKeys.v37536, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove23), (EN.Certificate.SharedKeys.v39822, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove24), (EN.Certificate.SharedKeys.v38391, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove59), (EN.Certificate.SharedKeys.v38442, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove60), (EN.Certificate.SharedKeys.v39024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove25), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove26), (EN.Certificate.SharedKeys.v39024, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove45), (EN.Certificate.SharedKeys.v39115, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove46), (EN.Certificate.SharedKeys.v39853, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove97), (EN.Certificate.SharedKeys.v39890, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove96), (EN.Certificate.SharedKeys.v39942, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove55), (EN.Certificate.SharedKeys.v40003, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove56), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove29), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove30), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove47), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove48), (EN.Certificate.SharedKeys.v40264, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove31), (EN.Certificate.SharedKeys.v40340, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-354591) 8388608, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03220, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v09093, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove125), (EN.Certificate.SharedKeys.v12834, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v12964, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove127), (EN.Certificate.SharedKeys.v14494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove128), (EN.Certificate.SharedKeys.v11201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove131), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove133), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove135), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v11825, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15486, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15507, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove139), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-785275) 33554432, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03222, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove141), (EN.Certificate.SharedKeys.v08467, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove142), (EN.Certificate.SharedKeys.v10532, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v10721, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove144), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v11069, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove146), (EN.Certificate.SharedKeys.v13934, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14007, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove148), (EN.Certificate.SharedKeys.v14375, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v11201, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove129), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v14860, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove131), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v11825, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove137), (EN.Certificate.SharedKeys.v15486, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15507, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove139), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-785275) 33554432, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-734199) 33554432, #[(⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03230, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove124), (EN.Certificate.SharedKeys.v06712, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove150), (EN.Certificate.SharedKeys.v08109, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove151), (EN.Certificate.SharedKeys.v10532, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove143), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove145), (EN.Certificate.SharedKeys.v10532, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove152), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove153), (EN.Certificate.SharedKeys.v13934, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove147), (EN.Certificate.SharedKeys.v14375, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove149), (EN.Certificate.SharedKeys.v12834, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove126), (EN.Certificate.SharedKeys.v14494, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove128), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove130), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove132), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove134), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove136), (EN.Certificate.SharedKeys.v15486, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove138), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows10944.maskMove140)]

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

end EN.Certificate.ReplayDegreeRows.Rows10992
end
