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
namespace EN.Certificate.ReplayDegreeRows.Rows10816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-24585) 2097152, #[(⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08960, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18579, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (EN.Certificate.SharedKeys.v19676, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20395, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21002, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26470, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28970, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26789, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27137, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30947, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31106, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37933, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28733, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32809, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29956, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33892, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38772, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37523, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39813, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38974, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39065, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39836, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39873, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40063, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40245, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40321, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-910061) 67108864, #[(⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08959, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22509, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22856, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26464, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26470, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28970, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30336, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30673, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36822, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36916, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37933, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37019, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38200, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37144, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38764, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38772, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37523, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39813, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v39923, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40057, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40063, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40245, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40321, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-739903) 67108864, #[(⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08958, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22587, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23086, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27128, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26789, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27137, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30947, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31106, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30336, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30673, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36822, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36916, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37933, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38414, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38965, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39056, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38974, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39065, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39836, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39873, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39923, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40057, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40063, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40245, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40321, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-969079) 67108864, #[(⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08957, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28112, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32563, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28725, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28733, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32809, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29956, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33892, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37019, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38200, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37144, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38764, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38772, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37523, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39813, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38414, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38965, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39056, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38974, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39065, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39836, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39873, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39923, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40057, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40162, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40063, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40168, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40245, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40321, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3378227) 67108864, #[(⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03431, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08969, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10792, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v10842, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove83), (EN.Certificate.SharedKeys.v11670, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13440, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14147, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14219, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14450, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13866, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14939, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v14979, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15328, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15477, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15599, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15617, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15769, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3338125) 33554432, #[(⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03440, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06900, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08188, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10792, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v11670, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10821, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (EN.Certificate.SharedKeys.v11714, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14147, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14450, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13256, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14575, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove123), (EN.Certificate.SharedKeys.v14939, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15328, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15027, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v15378, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove118), (EN.Certificate.SharedKeys.v15599, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15769, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-152003) 16777216, #[(⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03435, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove94), (EN.Certificate.SharedKeys.v08188, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10842, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove83), (EN.Certificate.SharedKeys.v11670, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10861, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove113), (EN.Certificate.SharedKeys.v11714, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14219, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14450, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13179, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14575, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove123), (EN.Certificate.SharedKeys.v14979, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15328, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15003, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove117), (EN.Certificate.SharedKeys.v15378, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove118), (EN.Certificate.SharedKeys.v15617, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15769, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-58301) 8388608, #[(⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03430, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v09071, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (EN.Certificate.SharedKeys.v10821, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (EN.Certificate.SharedKeys.v10861, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove113), (EN.Certificate.SharedKeys.v11714, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v13440, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14147, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14219, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14450, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v14001, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove116), (EN.Certificate.SharedKeys.v15027, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v15003, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove117), (EN.Certificate.SharedKeys.v15378, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove118), (EN.Certificate.SharedKeys.v15477, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15599, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15617, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15769, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-891005) 67108864, #[(⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03429, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12052, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove124), (EN.Certificate.SharedKeys.v13256, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13179, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14575, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove123), (EN.Certificate.SharedKeys.v13866, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14939, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v14979, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15328, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14001, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove116), (EN.Certificate.SharedKeys.v15027, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v15003, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove117), (EN.Certificate.SharedKeys.v15378, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove118), (EN.Certificate.SharedKeys.v15477, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15599, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15617, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15769, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-167431) 8388608, #[(⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08969, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17831, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19670, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19677, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v21003, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22860, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26915, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23082, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27127, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31105, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30676, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37988, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32564, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32792, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32817, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33893, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38201, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38765, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v38773, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38413, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39055, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39064, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39872, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40163, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40169, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40322, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-49843) 2097152, #[(⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08968, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18566, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19670, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20396, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21003, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26465, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26915, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28972, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26781, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27127, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30946, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31105, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36823, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37988, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28726, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32792, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29957, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33893, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37145, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38765, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37524, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38964, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39055, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39872, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40163, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40246, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40322, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1584365) 67108864, #[(⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08967, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18586, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (EN.Certificate.SharedKeys.v19677, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20396, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21003, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26472, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28972, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26787, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30946, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31105, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36831, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37988, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28748, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32817, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29957, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33893, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38773, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37524, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38973, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39064, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39872, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40064, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40169, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40246, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40322, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1124681) 67108864, #[(⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08966, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22513, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22860, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26465, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove53), (EN.Certificate.SharedKeys.v26915, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26472, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove68), (EN.Certificate.SharedKeys.v26924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28972, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30339, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30676, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36823, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36831, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37988, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37020, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38201, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37145, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38765, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38773, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37524, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v39924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40163, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40064, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40169, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40246, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40322, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-774375) 67108864, #[(⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08965, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22583, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23082, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26781, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27127, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26787, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30946, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31105, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30339, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30676, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36823, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove57), (EN.Certificate.SharedKeys.v36917, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36831, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove70), (EN.Certificate.SharedKeys.v36925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37988, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38362, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38413, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38964, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39055, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38973, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39064, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39872, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40163, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40064, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40169, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40246, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40322, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1529205) 67108864, #[(⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08964, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28113, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32564, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28726, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32792, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28748, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32817, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29957, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33893, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37020, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38201, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37145, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38765, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37170, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38773, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37524, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38362, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38413, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38964, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39055, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38973, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39064, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39872, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40163, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40064, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40169, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40246, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40322, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-228199) 33554432, #[(⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03513, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08975, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (EN.Certificate.SharedKeys.v10896, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v10896, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove113), (EN.Certificate.SharedKeys.v11754, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v13393, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove85), (EN.Certificate.SharedKeys.v14304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14484, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13900, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v15107, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15107, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove117), (EN.Certificate.SharedKeys.v15416, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15796, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows10816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-102693) 67108864, #[(⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03517, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove125), (EN.Certificate.SharedKeys.v07008, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08225, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10894, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v11753, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10896, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v11754, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14484, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13385, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14594, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15107, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15416, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15796, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-102693) 67108864, #[(⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-936921) 67108864, #[(⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03514, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08973, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10894, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v10894, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove83), (EN.Certificate.SharedKeys.v11753, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13393, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove85), (EN.Certificate.SharedKeys.v14304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14304, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14484, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13897, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15796, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-63413) 16777216, #[(⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03512, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12134, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13385, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13385, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14594, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v13897, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15103, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15413, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v13900, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v15107, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15107, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove117), (EN.Certificate.SharedKeys.v15416, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15796, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (33653) 67108864, #[(⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08975, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19681, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19681, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v21004, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30837, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23087, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27151, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27151, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31116, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32584, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32849, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32849, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33929, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38202, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39815, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38415, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39874, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39986, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40323, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-371519) 67108864, #[(⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08974, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove50), (EN.Certificate.SharedKeys.v18602, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19681, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20411, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21004, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26466, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28997, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30837, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26794, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27151, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30949, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31116, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32849, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33929, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37195, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37539, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39815, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38977, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39837, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39874, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40247, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40323, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-371519) 67108864, #[(⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-782133) 67108864, #[(⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08973, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22500, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26466, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26466, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove126), (EN.Certificate.SharedKeys.v26928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28997, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30837, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30324, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37030, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38202, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37195, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37195, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37539, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39815, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v39925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39986, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40247, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40323, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (31665) 67108864, #[(⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08972, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22588, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23087, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26794, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27151, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26794, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27151, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30949, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31116, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30324, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36825, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37937, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38364, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38415, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38977, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38977, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39837, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39874, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39986, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40247, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40323, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6835) 2097152, #[(⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08971, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28134, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32584, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32849, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28774, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32849, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33929, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37030, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38202, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37195, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37195, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38776, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37539, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39815, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38364, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38415, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38977, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38977, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39837, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39874, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39986, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40067, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40172, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40247, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40323, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-661817) 67108864, #[(⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08981, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17833, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19683, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19683, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v21006, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22846, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30839, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23089, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27152, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27152, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31117, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37990, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32582, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32847, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32847, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38203, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39816, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38416, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39875, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40324, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-225683) 33554432, #[(⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove50), (EN.Certificate.SharedKeys.v18603, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19683, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20412, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21006, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26468, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28998, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30839, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26795, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27152, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30950, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31117, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37990, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28771, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32847, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37540, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39816, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39838, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39875, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40248, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40324, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-225683) 33554432, #[(⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1483805) 67108864, #[(⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08979, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22502, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22846, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26468, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26468, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove126), (EN.Certificate.SharedKeys.v26930, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28998, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30839, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30326, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37990, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37031, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38203, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37540, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39816, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v39926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40248, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40324, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-185811) 33554432, #[(⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22589, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23089, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26795, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27152, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26795, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27152, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30950, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31117, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30326, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36827, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37938, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37990, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38365, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38416, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39838, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39875, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40248, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40324, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-588367) 67108864, #[(⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08977, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28131, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32582, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28771, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32847, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28771, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32847, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37031, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38203, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37196, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38777, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37540, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39816, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38365, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38416, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38978, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39838, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39875, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39926, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40068, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40248, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40324, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9747) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6143, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03328, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (EN.Certificate.SharedKeys.v10784, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (EN.Certificate.SharedKeys.v10784, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11634, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v13409, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14417, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v14945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15286, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15453, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15735, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (36987) 8388608, #[(⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03332, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove125), (EN.Certificate.SharedKeys.v06852, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08155, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove100), (EN.Certificate.SharedKeys.v11633, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10784, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove106), (EN.Certificate.SharedKeys.v11634, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14417, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13229, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14549, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v14942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove103), (EN.Certificate.SharedKeys.v15283, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v15286, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15735, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (36987) 8388608, #[(⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1382779) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03329, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove100), (EN.Certificate.SharedKeys.v10783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove101), (EN.Certificate.SharedKeys.v11633, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13409, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove102), (EN.Certificate.SharedKeys.v14092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14417, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove103), (EN.Certificate.SharedKeys.v14942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15283, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15453, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15735, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-280069) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03327, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12098, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13229, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13229, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14549, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v13922, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove103), (EN.Certificate.SharedKeys.v14942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15283, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v13925, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove10), (EN.Certificate.SharedKeys.v14945, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15286, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15453, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove105), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15561, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15735, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-542211) 67108864, #[(⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15343, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08987, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19684, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19684, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v21007, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22849, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30840, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31118, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30667, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37991, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32557, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32784, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32784, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33884, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38206, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38756, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v38756, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove108), (EN.Certificate.SharedKeys.v39806, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38419, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39878, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39988, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40325, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-368599) 33554432, #[(⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08986, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove50), (EN.Certificate.SharedKeys.v18572, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19684, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20389, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21007, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26470, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28962, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30840, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26797, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30951, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31118, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37939, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37991, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28719, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32784, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29948, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33884, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38756, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37515, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39806, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39841, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39878, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40249, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40325, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-368599) 33554432, #[(⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-137045) 16777216, #[(⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22503, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22849, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26470, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26470, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove126), (EN.Certificate.SharedKeys.v26931, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28962, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30840, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30331, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30667, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37939, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37991, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37012, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38206, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38756, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38756, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove108), (EN.Certificate.SharedKeys.v37515, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39806, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v39927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39988, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40249, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40325, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-334367) 67108864, #[(⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48115, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22592, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26797, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26797, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30951, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31118, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30331, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30667, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36830, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37939, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37991, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38368, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38419, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39841, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39878, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39988, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40249, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40325, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-56495) 33554432, #[(⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114031, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28107, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32557, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28719, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32784, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28719, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32784, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29948, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33884, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37012, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38206, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38756, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37135, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38756, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove108), (EN.Certificate.SharedKeys.v37515, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39806, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38368, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38419, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39841, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39878, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39927, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39988, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40069, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40174, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40249, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40325, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (33521) 33554432, #[(⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03448, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08994, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (EN.Certificate.SharedKeys.v10816, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v10908, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11722, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v13399, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove85), (EN.Certificate.SharedKeys.v14153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14264, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14456, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v15038, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15112, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15398, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15605, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-49461) 33554432, #[(⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03460, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06906, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08193, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10769, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v11676, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10816, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v11722, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14456, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13283, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14582, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v14928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15038, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15398, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15605, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-237879) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03455, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove94), (EN.Certificate.SharedKeys.v08193, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove83), (EN.Certificate.SharedKeys.v11676, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10908, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove95), (EN.Certificate.SharedKeys.v11722, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14264, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14456, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13378, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14582, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v15058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15112, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15398, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (65083) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03451, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08924, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10769, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v10880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove83), (EN.Certificate.SharedKeys.v11676, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13399, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove85), (EN.Certificate.SharedKeys.v14153, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14264, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14456, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13841, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15605, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-35379) 67108864, #[(⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03447, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12127, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13283, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13378, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14582, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove4), (EN.Certificate.SharedKeys.v13841, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove7), (EN.Certificate.SharedKeys.v15346, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v13932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v15038, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15112, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15398, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove12), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15605, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15775, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows10848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-493825) 33554432, #[(⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08994, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19685, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19688, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v21008, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22847, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26935, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30841, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23093, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31121, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36933, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37992, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32573, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38207, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38780, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v38782, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39819, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38421, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39075, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39077, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40175, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40177, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40326, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-842901) 67108864, #[(⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08993, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18580, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19685, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20403, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21008, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26469, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30841, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26798, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30953, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31121, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36933, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37941, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37992, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28738, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29975, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38780, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37533, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39819, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39075, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40070, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40175, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40250, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40326, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-623127) 67108864, #[(⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08992, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18604, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (EN.Certificate.SharedKeys.v19688, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20403, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21008, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26473, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove126), (EN.Certificate.SharedKeys.v26935, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30841, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26802, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30953, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31121, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37941, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37992, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28764, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29975, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37186, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38782, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37533, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39819, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38986, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39077, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40072, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40177, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40250, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40326, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-139413) 16777216, #[(⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08991, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22501, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove128), (EN.Certificate.SharedKeys.v22847, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26469, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26932, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26473, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove126), (EN.Certificate.SharedKeys.v26935, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28982, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30841, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30327, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36933, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37941, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37992, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37021, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove129), (EN.Certificate.SharedKeys.v38207, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38780, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37186, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38782, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37533, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39819, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v39928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40070, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40175, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40072, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40177, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40250, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40326, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1852271) 67108864, #[(⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08990, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22593, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23093, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26798, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27156, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26802, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27158, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30953, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31121, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30327, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36828, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36933, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36832, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37941, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37992, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38370, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38421, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39075, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38986, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39077, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40070, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40175, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40072, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40177, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40250, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40326, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-867171) 67108864, #[(⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v28123, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove79), (EN.Certificate.SharedKeys.v32573, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v28738, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32814, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v28764, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32835, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29975, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33914, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37021, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove129), (EN.Certificate.SharedKeys.v38207, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37165, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38780, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove107), (EN.Certificate.SharedKeys.v37186, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38782, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37533, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39819, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove109), (EN.Certificate.SharedKeys.v38370, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38421, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38984, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39075, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38986, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39077, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39880, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39928, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40070, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40175, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40072, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40177, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40250, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40326, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4929823) 67108864, #[(⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03497, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v09001, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove96), (EN.Certificate.SharedKeys.v10849, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v10915, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove113), (EN.Certificate.SharedKeys.v11747, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v13415, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove85), (EN.Certificate.SharedKeys.v14231, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14291, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14478, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14993, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15392, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15445, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15629, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15690, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-75681) 33554432, #[(⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03505, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v06938, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove89), (EN.Certificate.SharedKeys.v08220, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10847, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v11746, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10849, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove91), (EN.Certificate.SharedKeys.v11747, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14231, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14478, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13185, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v14589, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove111), (EN.Certificate.SharedKeys.v14989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15389, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v14993, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15392, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15629, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-336833) 33554432, #[(⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 767, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03501, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v07002, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove94), (EN.Certificate.SharedKeys.v08220, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove90), (EN.Certificate.SharedKeys.v10913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove83), (EN.Certificate.SharedKeys.v11746, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v10915, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove113), (EN.Certificate.SharedKeys.v11747, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove92), (EN.Certificate.SharedKeys.v14291, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14478, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13340, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14589, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove111), (EN.Certificate.SharedKeys.v15089, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15389, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15392, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15690, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-753187) 8388608, #[(⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03498, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v08998, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove81), (EN.Certificate.SharedKeys.v10847, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove82), (EN.Certificate.SharedKeys.v10913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove83), (EN.Certificate.SharedKeys.v11746, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove84), (EN.Certificate.SharedKeys.v13415, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove85), (EN.Certificate.SharedKeys.v14231, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove86), (EN.Certificate.SharedKeys.v14291, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove87), (EN.Certificate.SharedKeys.v14478, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove88), (EN.Certificate.SharedKeys.v13909, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15089, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15389, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v15445, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15629, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15690, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-442845) 67108864, #[(⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03496, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove0), (EN.Certificate.SharedKeys.v12058, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove1), (EN.Certificate.SharedKeys.v13185, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove2), (EN.Certificate.SharedKeys.v13340, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove3), (EN.Certificate.SharedKeys.v14589, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove111), (EN.Certificate.SharedKeys.v13909, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove5), (EN.Certificate.SharedKeys.v14989, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove6), (EN.Certificate.SharedKeys.v15089, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove104), (EN.Certificate.SharedKeys.v15389, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove8), (EN.Certificate.SharedKeys.v13913, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove9), (EN.Certificate.SharedKeys.v14993, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove93), (EN.Certificate.SharedKeys.v15092, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove11), (EN.Certificate.SharedKeys.v15392, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove110), (EN.Certificate.SharedKeys.v15445, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove13), (EN.Certificate.SharedKeys.v15629, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove14), (EN.Certificate.SharedKeys.v15690, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove15), (EN.Certificate.SharedKeys.v15791, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove16)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1458083) 67108864, #[(⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09001, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v17836, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove18), (EN.Certificate.SharedKeys.v19686, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v19689, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v21010, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v22850, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26936, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v30843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v23090, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v27154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v27157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v31120, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30665, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36936, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37993, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v32578, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove34), (EN.Certificate.SharedKeys.v32822, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v32840, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v33920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v38208, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v38781, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v38783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v39820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38420, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v39074, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39076, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39879, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39990, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40176, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40327, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2854745) 67108864, #[(⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09000, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18587, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove51), (EN.Certificate.SharedKeys.v19686, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove19), (EN.Certificate.SharedKeys.v20409, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21010, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26471, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v28994, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26796, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v30952, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31120, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v37942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37993, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28753, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove59), (EN.Certificate.SharedKeys.v32822, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove35), (EN.Certificate.SharedKeys.v29980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38781, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37537, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39074, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v39842, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39879, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40071, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40176, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40251, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40327, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-879149) 33554432, #[(⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08999, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v18605, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove99), (EN.Certificate.SharedKeys.v19689, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove20), (EN.Certificate.SharedKeys.v20409, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove52), (EN.Certificate.SharedKeys.v21010, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove21), (EN.Certificate.SharedKeys.v26475, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove126), (EN.Certificate.SharedKeys.v26936, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28994, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v26800, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30952, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31120, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v36834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36936, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37993, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v28768, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove80), (EN.Certificate.SharedKeys.v32840, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove36), (EN.Certificate.SharedKeys.v29980, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove60), (EN.Certificate.SharedKeys.v33920, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove37), (EN.Certificate.SharedKeys.v37191, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37537, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v38985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39076, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39842, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39879, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v40073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40251, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40327, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-318939) 33554432, #[(⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39655, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114159, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08998, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22504, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove67), (EN.Certificate.SharedKeys.v22850, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove22), (EN.Certificate.SharedKeys.v26471, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove97), (EN.Certificate.SharedKeys.v26934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove23), (EN.Certificate.SharedKeys.v26475, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove126), (EN.Certificate.SharedKeys.v26936, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove24), (EN.Certificate.SharedKeys.v28994, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove54), (EN.Certificate.SharedKeys.v30843, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove25), (EN.Certificate.SharedKeys.v30329, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30665, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36936, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37993, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v37027, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove71), (EN.Certificate.SharedKeys.v38208, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove38), (EN.Certificate.SharedKeys.v37173, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove61), (EN.Certificate.SharedKeys.v38781, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove39), (EN.Certificate.SharedKeys.v37191, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove72), (EN.Certificate.SharedKeys.v38783, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove40), (EN.Certificate.SharedKeys.v37537, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove62), (EN.Certificate.SharedKeys.v39820, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove41), (EN.Certificate.SharedKeys.v39929, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39990, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40071, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40176, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40251, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40327, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1372693) 67108864, #[(⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39662, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114167, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114168, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08997, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove17), (EN.Certificate.SharedKeys.v22590, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove75), (EN.Certificate.SharedKeys.v23090, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove26), (EN.Certificate.SharedKeys.v26796, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove55), (EN.Certificate.SharedKeys.v27154, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove27), (EN.Certificate.SharedKeys.v26800, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove76), (EN.Certificate.SharedKeys.v27157, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove28), (EN.Certificate.SharedKeys.v30952, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove56), (EN.Certificate.SharedKeys.v31120, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove29), (EN.Certificate.SharedKeys.v30329, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove69), (EN.Certificate.SharedKeys.v30665, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove30), (EN.Certificate.SharedKeys.v36829, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove98), (EN.Certificate.SharedKeys.v36934, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove31), (EN.Certificate.SharedKeys.v36834, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove127), (EN.Certificate.SharedKeys.v36936, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove32), (EN.Certificate.SharedKeys.v37942, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove58), (EN.Certificate.SharedKeys.v37993, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove33), (EN.Certificate.SharedKeys.v38369, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove77), (EN.Certificate.SharedKeys.v38420, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove42), (EN.Certificate.SharedKeys.v38983, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove63), (EN.Certificate.SharedKeys.v39074, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove43), (EN.Certificate.SharedKeys.v38985, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove78), (EN.Certificate.SharedKeys.v39076, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove44), (EN.Certificate.SharedKeys.v39842, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove64), (EN.Certificate.SharedKeys.v39879, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove45), (EN.Certificate.SharedKeys.v39929, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove73), (EN.Certificate.SharedKeys.v39990, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove46), (EN.Certificate.SharedKeys.v40071, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove65), (EN.Certificate.SharedKeys.v40176, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove47), (EN.Certificate.SharedKeys.v40073, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove74), (EN.Certificate.SharedKeys.v40178, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove48), (EN.Certificate.SharedKeys.v40251, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove66), (EN.Certificate.SharedKeys.v40327, EN.Certificate.ReplayDegreeMaskMoves.Rows10752.maskMove49)]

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

end EN.Certificate.ReplayDegreeRows.Rows10864
end
