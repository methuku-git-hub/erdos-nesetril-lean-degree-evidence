module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10176
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (17781) 262144, #[(⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v17776, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (EN.Certificate.SharedKeys.v19525, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v19528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20941, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v22695, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v26741, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v26743, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v30759, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v22899, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26994, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v26996, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30993, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v30435, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v36792, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v36795, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v32047, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v32186, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v32197, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v33148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v38145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v38175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v38181, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (EN.Certificate.SharedKeys.v38223, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38248, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38335, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38337, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38436, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38484, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38592, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38594, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (335519) 33554432, #[(⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08594, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (EN.Certificate.SharedKeys.v19525, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v20029, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20941, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24733, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26741, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v28127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30759, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26507, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v26994, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v30873, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30993, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34740, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36792, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v37860, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32186, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v29693, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32252, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v37029, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38223, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38281, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38335, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38385, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38436, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38592, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (4751153) 33554432, #[(⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08593, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (EN.Certificate.SharedKeys.v19528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20029, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20941, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24754, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26743, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30759, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26511, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v26996, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30873, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30993, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34748, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36795, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37860, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27543, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32197, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29693, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32254, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38181, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (EN.Certificate.SharedKeys.v37029, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38223, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38282, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38337, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38385, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38436, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38594, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6046549) 67108864, #[(⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08592, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21662, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (EN.Certificate.SharedKeys.v22695, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v24733, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26741, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v24754, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26743, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30759, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v25078, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30435, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34740, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36792, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34748, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36795, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37860, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v23542, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32252, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32254, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38181, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (EN.Certificate.SharedKeys.v37029, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38223, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v32360, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38484, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38592, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38594, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1071117) 67108864, #[(⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08591, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21907, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (EN.Certificate.SharedKeys.v22899, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26507, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v26994, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v26511, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v26996, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30873, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30993, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v25078, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30435, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34740, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36792, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34748, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36795, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37860, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37896, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v31294, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (EN.Certificate.SharedKeys.v38248, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38281, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38335, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38282, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38337, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38385, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38436, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32360, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38484, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38592, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38594, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (430703) 4194304, #[(⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08590, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v22659, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (EN.Certificate.SharedKeys.v32047, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v27529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32186, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v27543, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32197, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29693, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v23542, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32252, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32254, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38181, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove40), (EN.Certificate.SharedKeys.v37029, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38223, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v31294, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (EN.Certificate.SharedKeys.v38248, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38281, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38335, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38282, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38337, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38385, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38436, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32360, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38484, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38592, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38594, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-408345) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove116), (EN.Certificate.SharedKeys.v01449, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (EN.Certificate.SharedKeys.v01752, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove118), (EN.Certificate.SharedKeys.v02786, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove119), (EN.Certificate.SharedKeys.v03275, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02791, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove121), (EN.Certificate.SharedKeys.v03277, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (EN.Certificate.SharedKeys.v03521, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove123), (EN.Certificate.SharedKeys.v03642, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-408345) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1770581) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02213, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove126), (EN.Certificate.SharedKeys.v02791, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove121), (EN.Certificate.SharedKeys.v02791, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03277, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (EN.Certificate.SharedKeys.v03269, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03521, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove123), (EN.Certificate.SharedKeys.v03521, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03642, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-171661) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02205, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (EN.Certificate.SharedKeys.v02786, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove119), (EN.Certificate.SharedKeys.v02786, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03275, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03269, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03521, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove123), (EN.Certificate.SharedKeys.v03521, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03642, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-861087) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02204, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v08601, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (EN.Certificate.SharedKeys.v12424, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v09803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12588, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v09803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12588, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v10974, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13391, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v12827, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v13025, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove133), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove134), (EN.Certificate.SharedKeys.v13600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove135), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove136), (EN.Certificate.SharedKeys.v14026, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-63607) 8388608, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02209, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove90), (EN.Certificate.SharedKeys.v05264, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (EN.Certificate.SharedKeys.v06586, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v07476, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v09029, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08839, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09319, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v12085, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12199, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12588, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v10974, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13391, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove133), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove134), (EN.Certificate.SharedKeys.v14026, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-63607) 8388608, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (373169) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02214, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v04621, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (EN.Certificate.SharedKeys.v06586, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v06586, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v09029, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v06806, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v09319, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v09319, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12199, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12424, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v12588, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v12588, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v13391, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13025, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove134), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove136), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32773) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02206, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05881, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove1), (EN.Certificate.SharedKeys.v06806, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v08839, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09319, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v08839, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09319, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12085, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12199, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12827, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v13025, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove133), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove134), (EN.Certificate.SharedKeys.v13600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove135), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove136), (EN.Certificate.SharedKeys.v14026, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-548431) 67108864, #[(⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08601, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v17777, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (EN.Certificate.SharedKeys.v19529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v19529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20942, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v22705, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v26745, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v26745, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v30761, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v22912, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (EN.Certificate.SharedKeys.v26998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30996, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v30455, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove114), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v32032, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v33119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v38131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v38146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v38146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v38224, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38250, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38437, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38485, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-66397) 8388608, #[(⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove50), (EN.Certificate.SharedKeys.v18119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (EN.Certificate.SharedKeys.v19529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v20013, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20942, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26745, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v28101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30761, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26521, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v26998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (EN.Certificate.SharedKeys.v30876, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30996, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34741, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove114), (EN.Certificate.SharedKeys.v37861, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27510, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v29677, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32255, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v37009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38224, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove110), (EN.Certificate.SharedKeys.v38338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38386, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38437, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (EN.Certificate.SharedKeys.v38595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-66397) 8388608, #[(⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-232659) 33554432, #[(⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44461, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08599, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21663, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (EN.Certificate.SharedKeys.v22705, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v24720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26745, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v24720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26745, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30761, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v25085, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30455, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34741, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove114), (EN.Certificate.SharedKeys.v34741, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37861, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v23543, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32255, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32255, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38224, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v32369, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38485, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (EN.Certificate.SharedKeys.v38595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-20787) 2097152, #[(⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113971, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08598, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21926, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (EN.Certificate.SharedKeys.v22912, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26521, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v26998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (EN.Certificate.SharedKeys.v26521, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v26998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30876, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30996, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v25085, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30455, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34741, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove114), (EN.Certificate.SharedKeys.v34741, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37861, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v31309, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38250, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove110), (EN.Certificate.SharedKeys.v38338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38386, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38437, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32369, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38485, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (EN.Certificate.SharedKeys.v38595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-702687) 67108864, #[(⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113971, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08597, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v22674, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (EN.Certificate.SharedKeys.v32032, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v27510, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v27510, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32155, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29677, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33119, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v23543, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32255, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32255, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38146, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38224, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v31309, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38250, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove110), (EN.Certificate.SharedKeys.v38338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38386, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38437, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32369, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38485, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (EN.Certificate.SharedKeys.v38595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-560783) 33554432, #[(⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00563, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01468, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (EN.Certificate.SharedKeys.v01763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (EN.Certificate.SharedKeys.v02810, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove119), (EN.Certificate.SharedKeys.v03292, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02841, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove121), (EN.Certificate.SharedKeys.v03308, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03551, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove123), (EN.Certificate.SharedKeys.v03668, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1764791) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00553, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01505, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove140), (EN.Certificate.SharedKeys.v01763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (EN.Certificate.SharedKeys.v02867, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03292, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02883, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03308, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03564, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03668, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-223351) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00547, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02101, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (EN.Certificate.SharedKeys.v02810, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove119), (EN.Certificate.SharedKeys.v02867, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03292, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03212, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03551, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove123), (EN.Certificate.SharedKeys.v03564, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03668, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-955281) 16777216, #[(⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00545, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02221, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove126), (EN.Certificate.SharedKeys.v02841, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove121), (EN.Certificate.SharedKeys.v02883, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03308, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03212, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03551, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove123), (EN.Certificate.SharedKeys.v03564, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03668, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1603427) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02088, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v08608, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (EN.Certificate.SharedKeys.v12390, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v09810, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v09831, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12616, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v10980, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13396, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v12790, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12923, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13506, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13709, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13553, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13756, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13986, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14262, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-871993) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02097, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05222, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (EN.Certificate.SharedKeys.v06432, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v07481, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v08936, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08685, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09204, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v12037, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12156, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09810, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v10980, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13396, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13506, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13709, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13986, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14262, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (47727) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02093, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05285, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove103), (EN.Certificate.SharedKeys.v06481, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v07481, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v08936, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08734, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09245, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12037, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12156, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09831, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12616, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v10980, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13396, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13553, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13756, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13986, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14262, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-667209) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v04579, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (EN.Certificate.SharedKeys.v06432, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v06481, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v08936, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v06704, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v09204, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v09245, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12156, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12390, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v12595, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v12616, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v13396, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v12923, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13709, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13756, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14262, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (37063) 33554432, #[(⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02090, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05858, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove1), (EN.Certificate.SharedKeys.v06704, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v08685, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09204, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v08734, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09245, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12037, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12156, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12790, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12923, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13506, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13709, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13553, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13756, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13986, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14262, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2344131) 67108864, #[(⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08608, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v17778, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (EN.Certificate.SharedKeys.v19530, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v19533, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20943, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v22699, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v26746, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v26749, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v30762, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v22913, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v27001, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (EN.Certificate.SharedKeys.v27003, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v30444, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v36799, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v36808, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v32033, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v32157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v32159, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v33121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v38132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v38148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v38150, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v38225, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38251, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (EN.Certificate.SharedKeys.v38339, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38341, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38486, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38596, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38598, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38714, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-774723) 33554432, #[(⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18120, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (EN.Certificate.SharedKeys.v19530, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v20014, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20943, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26746, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v28102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30762, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26522, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27001, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (EN.Certificate.SharedKeys.v30878, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36799, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v37863, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27511, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v29678, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32216, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v37010, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38225, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38263, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38339, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38387, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38502, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38596, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38653, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38714, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (190067) 67108864, #[(⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08606, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18125, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (EN.Certificate.SharedKeys.v19533, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20014, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20943, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24724, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26749, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30762, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27003, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30878, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34732, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36808, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37863, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27516, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32159, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29678, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32225, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38150, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37010, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38225, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38271, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38341, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38387, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38516, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38598, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38653, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38714, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-83975) 8388608, #[(⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08605, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21653, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (EN.Certificate.SharedKeys.v22699, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v24712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26746, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v24724, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26749, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30762, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v25069, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30444, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36799, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34732, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36808, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37863, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v23530, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32216, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32225, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38150, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37010, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38225, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v32340, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38486, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38502, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38596, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38516, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38598, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38653, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38714, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (309235) 67108864, #[(⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08604, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21925, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (EN.Certificate.SharedKeys.v22913, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26522, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27001, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (EN.Certificate.SharedKeys.v26526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27003, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30878, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v25069, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30444, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36799, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34732, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36808, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37863, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v31305, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38251, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (EN.Certificate.SharedKeys.v38263, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38339, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38271, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38341, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38387, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32340, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38486, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38502, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38596, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38516, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38598, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38653, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38714, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-85211) 16777216, #[(⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08603, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v22668, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (EN.Certificate.SharedKeys.v32033, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v27511, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v27516, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32159, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29678, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v23530, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32216, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38148, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32225, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38150, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37010, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38225, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v31305, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38251, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (EN.Certificate.SharedKeys.v38263, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38339, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38271, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38341, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38387, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32340, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38486, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38502, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38596, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38516, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38598, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38653, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38714, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1692277) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00561, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01465, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (EN.Certificate.SharedKeys.v01760, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove118), (EN.Certificate.SharedKeys.v02807, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove119), (EN.Certificate.SharedKeys.v03287, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02846, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove121), (EN.Certificate.SharedKeys.v03310, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (EN.Certificate.SharedKeys.v03549, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove123), (EN.Certificate.SharedKeys.v03666, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-558191) 33554432, #[(⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00551, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01502, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove140), (EN.Certificate.SharedKeys.v01760, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove118), (EN.Certificate.SharedKeys.v02862, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03287, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02888, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03310, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (EN.Certificate.SharedKeys.v03562, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03666, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-10051161) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00542, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02233, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove126), (EN.Certificate.SharedKeys.v02846, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove121), (EN.Certificate.SharedKeys.v02888, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03310, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (EN.Certificate.SharedKeys.v03207, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03549, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove123), (EN.Certificate.SharedKeys.v03562, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03666, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-52397) 33554432, #[(⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00545, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02089, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (EN.Certificate.SharedKeys.v02807, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove119), (EN.Certificate.SharedKeys.v02862, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03287, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03207, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03549, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove123), (EN.Certificate.SharedKeys.v03562, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03666, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4667043) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02220, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v08615, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (EN.Certificate.SharedKeys.v12429, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v09824, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12609, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v09838, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12623, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v10986, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13403, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v12794, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove106), (EN.Certificate.SharedKeys.v13018, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13810, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13612, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove135), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove136), (EN.Certificate.SharedKeys.v14032, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-685749) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 695, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02229, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05271, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (EN.Certificate.SharedKeys.v06593, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v07488, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v09042, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08811, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09305, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v12090, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09824, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12609, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v10986, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13403, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13810, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v14032, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-75627) 33554432, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02225, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05299, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove103), (EN.Certificate.SharedKeys.v06607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v07488, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v09042, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08853, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09332, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12090, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09838, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12623, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v10986, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13403, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13612, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove135), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove136), (EN.Certificate.SharedKeys.v14032, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1581795) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02234, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v04626, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (EN.Certificate.SharedKeys.v06593, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v06607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v09042, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v06787, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v09305, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v09332, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12429, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v12609, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v12623, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v13403, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13018, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13810, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove136), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-81017) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02222, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05859, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove107), (EN.Certificate.SharedKeys.v06787, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v08811, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09305, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v08853, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09332, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12090, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12794, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove106), (EN.Certificate.SharedKeys.v13018, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13810, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13612, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove135), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove136), (EN.Certificate.SharedKeys.v14032, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-749079) 33554432, #[(⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08615, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v17779, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (EN.Certificate.SharedKeys.v19531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v19534, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20944, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v22706, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v26748, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v26750, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v30763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v22906, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (EN.Certificate.SharedKeys.v27002, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v30452, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v36805, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v32034, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v32158, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v32160, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v33122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v38133, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v38149, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v38151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v38226, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38251, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38340, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38342, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38487, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38597, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38599, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38715, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1486143) 16777216, #[(⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08614, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (EN.Certificate.SharedKeys.v19531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v20015, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20944, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24721, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26748, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v28104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26515, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v26999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (EN.Certificate.SharedKeys.v30877, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34738, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36805, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v37864, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27512, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32158, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v29679, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32256, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38149, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v37011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38226, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38284, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove110), (EN.Certificate.SharedKeys.v38340, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38388, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (EN.Certificate.SharedKeys.v38597, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38715, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2186769) 67108864, #[(⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08613, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18126, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (EN.Certificate.SharedKeys.v19534, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20015, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20944, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24727, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26750, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26524, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27002, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30877, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34743, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37864, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27517, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32160, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29679, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32258, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38226, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38342, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38388, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38599, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38715, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (23539) 67108864, #[(⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08612, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21664, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (EN.Certificate.SharedKeys.v22706, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v24721, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26748, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v24727, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26750, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v25079, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30452, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34738, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36805, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34743, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37864, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v23544, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38133, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32256, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38149, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32258, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38226, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v32366, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38487, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (EN.Certificate.SharedKeys.v38597, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38599, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38715, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1092133) 33554432, #[(⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08611, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21910, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (EN.Certificate.SharedKeys.v22906, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26515, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v26999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove108), (EN.Certificate.SharedKeys.v26524, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27002, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30877, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v30998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v25079, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30452, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34738, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36805, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34743, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove115), (EN.Certificate.SharedKeys.v37864, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37917, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v31305, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (EN.Certificate.SharedKeys.v38251, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38284, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove110), (EN.Certificate.SharedKeys.v38340, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38342, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38388, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32366, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38487, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (EN.Certificate.SharedKeys.v38597, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38599, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38715, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2227319) 67108864, #[(⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08610, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v22675, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (EN.Certificate.SharedKeys.v32034, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v27512, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32158, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v27517, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32160, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29679, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v23544, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38133, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32256, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38149, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32258, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38151, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38226, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v31305, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (EN.Certificate.SharedKeys.v38251, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38284, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove110), (EN.Certificate.SharedKeys.v38340, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38342, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38388, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32366, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38487, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove111), (EN.Certificate.SharedKeys.v38597, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38599, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38715, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1739685) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00598, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (EN.Certificate.SharedKeys.v01779, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (EN.Certificate.SharedKeys.v02795, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v03341, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02927, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03465, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03705, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1334511) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00588, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01663, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove140), (EN.Certificate.SharedKeys.v01779, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (EN.Certificate.SharedKeys.v03025, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03341, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03056, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03465, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03705, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-562101) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00582, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02043, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (EN.Certificate.SharedKeys.v02795, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v03025, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03341, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03705, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-336317) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00580, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02242, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove126), (EN.Certificate.SharedKeys.v02927, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03056, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03465, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03104, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03705, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (149) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02030, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v08622, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (EN.Certificate.SharedKeys.v12373, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v09859, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12647, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (EN.Certificate.SharedKeys.v09985, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12672, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v10999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13417, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (EN.Certificate.SharedKeys.v12747, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12875, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13459, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13662, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13520, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13966, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-732253) 33554432, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02039, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05215, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (EN.Certificate.SharedKeys.v06404, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v07499, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v08909, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08657, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09179, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v12020, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09859, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12647, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (EN.Certificate.SharedKeys.v10999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13417, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (EN.Certificate.SharedKeys.v13459, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13662, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13966, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-200677) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02035, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05369, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove103), (EN.Certificate.SharedKeys.v06460, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v07499, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v08909, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08713, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12020, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09985, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12672, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v10999, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13417, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (EN.Certificate.SharedKeys.v13520, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13966, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (96805) 8388608, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02044, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v04561, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (EN.Certificate.SharedKeys.v06404, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v06460, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v08909, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v06656, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v09179, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12373, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v12647, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (EN.Certificate.SharedKeys.v12672, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v13417, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (EN.Certificate.SharedKeys.v12875, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13662, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1453789) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02032, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05822, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove1), (EN.Certificate.SharedKeys.v06656, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v08657, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09179, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v08713, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12020, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12747, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12875, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13459, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13662, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13520, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13723, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13966, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14242, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3544591) 67108864, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08622, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v17780, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (EN.Certificate.SharedKeys.v19535, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v19547, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20945, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v22696, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v26752, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v26767, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v30765, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v22914, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v27005, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v27012, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v31013, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v30438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v36796, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v32038, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v32174, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v32189, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v33137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v38137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v38176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38252, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (EN.Certificate.SharedKeys.v38343, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38350, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38440, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38488, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1079653) 33554432, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08621, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18127, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (EN.Certificate.SharedKeys.v19535, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v20018, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20945, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24711, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26752, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v28108, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30765, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27005, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v30887, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31013, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36796, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v37867, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27519, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32174, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v29682, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32210, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v37015, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38256, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38343, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38389, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38440, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38494, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38655, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (109151) 16777216, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08620, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18152, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (EN.Certificate.SharedKeys.v19547, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20018, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20945, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24746, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26767, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28108, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30765, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26541, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27012, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30887, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31013, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37867, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27549, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32189, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29682, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37015, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38266, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38350, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38389, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38440, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38511, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38655, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-229177) 8388608, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08619, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21649, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (EN.Certificate.SharedKeys.v22696, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v24711, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26752, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v24746, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26767, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28108, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30765, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v25062, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36796, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37867, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v23526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32210, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37015, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38488, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38494, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38511, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38655, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10288
end
