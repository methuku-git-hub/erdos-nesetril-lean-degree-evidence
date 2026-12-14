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
namespace EN.Certificate.ReplayDegreeRows.Rows10304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (735531) 67108864, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08618, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21923, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (EN.Certificate.SharedKeys.v22914, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27005, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v26541, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27012, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30887, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31013, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v25062, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36796, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36813, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37867, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37918, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v31299, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38252, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (EN.Certificate.SharedKeys.v38256, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38343, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38266, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38350, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38389, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38440, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38488, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38494, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38511, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38655, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1588971) 33554432, #[(⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08617, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v22665, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (EN.Certificate.SharedKeys.v32038, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v27519, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32174, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v27549, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32189, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29682, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v23526, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38137, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32210, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38162, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32220, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37015, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38227, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v31299, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38252, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (EN.Certificate.SharedKeys.v38256, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38343, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38266, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38350, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38389, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38440, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38488, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38494, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38511, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38607, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38655, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1007847) 16777216, #[(⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00624, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01544, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (EN.Certificate.SharedKeys.v01794, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (EN.Certificate.SharedKeys.v02822, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v03373, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02829, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03378, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03540, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1449139) 16777216, #[(⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00617, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01681, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove140), (EN.Certificate.SharedKeys.v01794, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (EN.Certificate.SharedKeys.v03035, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03373, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03040, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03378, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03617, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4632887) 67108864, #[(⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00612, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02122, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove126), (EN.Certificate.SharedKeys.v02829, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03040, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03378, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03540, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03617, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1014603) 16777216, #[(⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00614, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (EN.Certificate.SharedKeys.v02822, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v03035, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03373, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03157, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03540, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03617, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (64953) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02109, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v08629, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (EN.Certificate.SharedKeys.v12396, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v09873, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12659, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v09992, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12704, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v11012, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13428, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v12781, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12909, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13499, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13702, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13560, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13993, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14269, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (354999) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02118, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05229, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (EN.Certificate.SharedKeys.v06439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v07506, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v08950, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08678, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09198, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v12043, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09873, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12659, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v11012, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13428, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13499, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13702, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13993, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14269, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-225261) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02114, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05383, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove103), (EN.Certificate.SharedKeys.v06502, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v07506, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v08950, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08748, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09259, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12043, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09992, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12704, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v11012, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13428, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13560, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13993, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14269, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-143019) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02123, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v04585, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (EN.Certificate.SharedKeys.v06439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v06502, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v08950, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v06683, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v09198, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v09259, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12396, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v12659, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v12704, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v13428, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v12909, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13702, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14269, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-234075) 16777216, #[(⟨5, 187, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05842, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove1), (EN.Certificate.SharedKeys.v06683, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v08678, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09198, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v08748, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09259, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12043, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12781, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12909, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13499, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13702, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13560, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13993, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14269, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (24493) 67108864, #[(⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08629, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v17781, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (EN.Certificate.SharedKeys.v19536, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v19548, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20947, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v22700, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v26754, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v26768, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v30767, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v22907, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v27000, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v27011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v31009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v30441, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v36797, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v36815, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37919, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v32039, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v32175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v32190, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v33138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v38138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v38177, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38253, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38344, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38351, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38441, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38489, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38717, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1433) 4194304, #[(⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08628, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18128, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (EN.Certificate.SharedKeys.v19536, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v20019, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20947, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24713, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26754, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v28110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30767, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26516, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27000, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v30882, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36797, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v37868, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37919, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27520, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v29684, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32217, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v37017, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38261, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38344, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38390, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38441, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38656, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38717, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-335441) 67108864, #[(⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08627, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18153, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (EN.Certificate.SharedKeys.v19548, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20019, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20947, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24749, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26768, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30767, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26538, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30882, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34734, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36815, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37868, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37919, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27550, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32190, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29684, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38177, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37017, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38273, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38351, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38390, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38441, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38518, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38656, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38717, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1533417) 67108864, #[(⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08626, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21654, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (EN.Certificate.SharedKeys.v22700, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v24713, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26754, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v24749, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26768, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28110, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30767, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v25065, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30441, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36797, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34734, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36815, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37868, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37919, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v23531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32217, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38177, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37017, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v32337, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38489, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38518, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38656, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38717, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1423355) 67108864, #[(⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08625, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21908, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (EN.Certificate.SharedKeys.v22907, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26516, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27000, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v26538, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30882, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v25065, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30441, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36797, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34734, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36815, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37868, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37919, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v31302, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38253, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38261, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38344, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38273, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38351, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38390, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38441, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32337, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38489, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38518, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38656, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38717, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (363907) 16777216, #[(⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08624, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v22669, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (EN.Certificate.SharedKeys.v32039, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v27520, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v27550, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32190, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29684, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v23531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32217, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38163, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32228, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38177, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37017, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38228, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v31302, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38253, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38261, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38344, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38273, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38351, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38390, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38441, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32337, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38489, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38518, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38608, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38656, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38717, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-206737) 4194304, #[(⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00647, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove116), (EN.Certificate.SharedKeys.v01584, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (EN.Certificate.SharedKeys.v01811, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (EN.Certificate.SharedKeys.v02871, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v03399, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03003, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03481, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03571, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03733, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-206737) 4194304, #[(⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3570389) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00641, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02060, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (EN.Certificate.SharedKeys.v02871, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v02871, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove145), (EN.Certificate.SharedKeys.v03399, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03571, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03571, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove146), (EN.Certificate.SharedKeys.v03733, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4581) 65536, #[(⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00639, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02263, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove126), (EN.Certificate.SharedKeys.v03003, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03003, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove147), (EN.Certificate.SharedKeys.v03481, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove139), (EN.Certificate.SharedKeys.v03121, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03571, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03571, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove146), (EN.Certificate.SharedKeys.v03733, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1311729) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02051, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v08635, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (EN.Certificate.SharedKeys.v12379, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v09880, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (EN.Certificate.SharedKeys.v09880, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v11019, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13421, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (EN.Certificate.SharedKeys.v12754, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12882, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13466, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13669, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13466, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13669, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13973, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14249, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-55601) 8388608, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02056, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove90), (EN.Certificate.SharedKeys.v05243, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (EN.Certificate.SharedKeys.v06411, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v07512, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v08916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08664, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09185, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v12026, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12144, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09880, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (EN.Certificate.SharedKeys.v11019, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13421, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (EN.Certificate.SharedKeys.v13466, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13669, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13973, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14249, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-55601) 8388608, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (350267) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02061, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v04567, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (EN.Certificate.SharedKeys.v06411, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v06411, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v08916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v06663, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v09185, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v09185, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12144, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12379, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v12651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove100), (EN.Certificate.SharedKeys.v12651, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v13421, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove102), (EN.Certificate.SharedKeys.v12882, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13669, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13669, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14249, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (800077) 67108864, #[(⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5875, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02053, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05829, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove1), (EN.Certificate.SharedKeys.v06663, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v08664, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09185, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v08664, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09185, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12026, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12144, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12754, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12882, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13466, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13669, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13466, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13669, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v13973, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14249, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1282103) 67108864, #[(⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113967, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08635, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v17782, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (EN.Certificate.SharedKeys.v19538, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v19538, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20948, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v22697, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v26755, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v26755, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v30768, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v22915, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v27009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v27009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (EN.Certificate.SharedKeys.v31014, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v30439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v36801, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v36801, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37920, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v32040, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v32176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v32176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v33139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v38139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v38229, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38254, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38442, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38490, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-579741) 33554432, #[(⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08634, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove50), (EN.Certificate.SharedKeys.v18132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (EN.Certificate.SharedKeys.v19538, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v20020, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20948, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26755, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v28111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30768, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v30888, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31014, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36801, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v37869, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37920, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27524, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v29685, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v37018, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38229, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38257, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38391, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38442, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38657, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-579741) 33554432, #[(⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-521805) 67108864, #[(⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44461, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111594, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08633, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21650, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (EN.Certificate.SharedKeys.v22697, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v24716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26755, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v24716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26755, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28111, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30768, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v25063, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36801, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36801, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37869, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37920, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v23527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37018, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38229, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v32332, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38490, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38657, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-314759) 67108864, #[(⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111594, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113971, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08632, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21924, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (EN.Certificate.SharedKeys.v22915, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v26531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27009, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (EN.Certificate.SharedKeys.v30888, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31014, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v25063, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30439, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36801, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36801, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37869, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37920, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v31300, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38254, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (EN.Certificate.SharedKeys.v38257, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38257, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38391, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38442, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32332, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38490, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38657, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1255035) 16777216, #[(⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44857, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113971, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08631, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v22666, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (EN.Certificate.SharedKeys.v32040, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v27524, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v27524, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32176, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29685, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v23527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38164, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37018, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38229, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v31300, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38254, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove141), (EN.Certificate.SharedKeys.v38257, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38257, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38345, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38391, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38442, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32332, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38490, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38657, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38718, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-31037677) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00665, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01605, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove148), (EN.Certificate.SharedKeys.v01822, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (EN.Certificate.SharedKeys.v02961, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove145), (EN.Certificate.SharedKeys.v03423, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02913, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove147), (EN.Certificate.SharedKeys.v03428, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove149), (EN.Certificate.SharedKeys.v03592, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove150), (EN.Certificate.SharedKeys.v03747, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1950911) 33554432, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00667, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove151), (EN.Certificate.SharedKeys.v01602, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (EN.Certificate.SharedKeys.v01822, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove138), (EN.Certificate.SharedKeys.v02906, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v03423, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02968, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03428, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove149), (EN.Certificate.SharedKeys.v03588, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03747, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-15969201) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00660, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove152), (EN.Certificate.SharedKeys.v02968, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v02913, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove147), (EN.Certificate.SharedKeys.v03428, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove149), (EN.Certificate.SharedKeys.v03170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03588, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03592, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove150), (EN.Certificate.SharedKeys.v03747, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1290765) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00662, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02131, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (EN.Certificate.SharedKeys.v02906, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v02961, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove145), (EN.Certificate.SharedKeys.v03423, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03588, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03592, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove150), (EN.Certificate.SharedKeys.v03747, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1956129) 33554432, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02130, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v08642, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (EN.Certificate.SharedKeys.v12402, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v09887, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12666, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v09957, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12697, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v11030, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v12786, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13513, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13546, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13749, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14000, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14276, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-986415) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02139, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05257, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (EN.Certificate.SharedKeys.v06453, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v07518, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v08964, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08699, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v12050, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09887, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12666, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v11030, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13513, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v14000, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14276, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3000305) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02135, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05320, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove103), (EN.Certificate.SharedKeys.v06488, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v07518, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v08964, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08727, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09238, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12050, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09957, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12697, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v11030, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13546, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13749, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14000, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14276, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1619379) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02144, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v04591, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (EN.Certificate.SharedKeys.v06453, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v06488, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v08964, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v06690, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v09211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v09238, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12402, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v12666, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v12697, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove101), (EN.Certificate.SharedKeys.v13438, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v12916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13749, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14276, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1688549) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02132, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05847, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove1), (EN.Certificate.SharedKeys.v06690, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v08699, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09211, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v08727, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09238, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12050, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12175, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12786, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove9), (EN.Certificate.SharedKeys.v12916, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13513, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13716, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13546, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13749, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14000, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14276, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-454047) 4194304, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08642, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v17783, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (EN.Certificate.SharedKeys.v19539, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v19542, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20950, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v22701, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v26756, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v26764, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v30770, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v22908, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove153), (EN.Certificate.SharedKeys.v27007, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v27004, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (EN.Certificate.SharedKeys.v31011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove154), (EN.Certificate.SharedKeys.v30442, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v36803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v36807, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37921, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v32041, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v32177, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v32183, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v33140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v38140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v38165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v38171, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v38230, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38255, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove155), (EN.Certificate.SharedKeys.v38346, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38348, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38443, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38603, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38605, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1067869) 67108864, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08641, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18133, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (EN.Certificate.SharedKeys.v19539, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v20021, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20950, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26756, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v28113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30770, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27007, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v30885, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove156), (EN.Certificate.SharedKeys.v31011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove154), (EN.Certificate.SharedKeys.v34721, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v37870, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37921, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27525, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32177, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v29687, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32219, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v37020, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38230, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38265, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38346, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38392, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38443, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38504, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38603, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38658, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1104135) 67108864, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08640, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18138, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (EN.Certificate.SharedKeys.v19542, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20021, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20950, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24731, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26764, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30770, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26520, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27004, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (EN.Certificate.SharedKeys.v30885, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove156), (EN.Certificate.SharedKeys.v31011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove154), (EN.Certificate.SharedKeys.v34731, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36807, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37870, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37921, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32183, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29687, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32226, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38171, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37020, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38230, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38270, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38348, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38392, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38443, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38515, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38605, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38658, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (150973) 16777216, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08639, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21655, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (EN.Certificate.SharedKeys.v22701, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v24719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26756, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v24731, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26764, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28113, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30770, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v25066, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30442, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34721, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34731, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36807, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37870, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37921, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v23532, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32219, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32226, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38171, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37020, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38230, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v32338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38504, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38603, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38515, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38605, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38658, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-10614021) 67108864, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08638, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21909, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove157), (EN.Certificate.SharedKeys.v22908, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove153), (EN.Certificate.SharedKeys.v26529, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v27007, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v26520, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27004, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove28), (EN.Certificate.SharedKeys.v30885, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove156), (EN.Certificate.SharedKeys.v31011, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove154), (EN.Certificate.SharedKeys.v25066, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30442, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34721, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34731, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36807, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37870, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37921, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v31303, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38255, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove155), (EN.Certificate.SharedKeys.v38265, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38346, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38270, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38348, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38392, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38443, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38504, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38603, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38515, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38605, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38658, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1729775) 16777216, #[(⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08637, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v22670, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (EN.Certificate.SharedKeys.v32041, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v27525, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32177, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v27531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32183, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29687, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove104), (EN.Certificate.SharedKeys.v33140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v23532, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38140, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32219, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38165, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32226, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38171, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37020, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38230, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v31303, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove77), (EN.Certificate.SharedKeys.v38255, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove155), (EN.Certificate.SharedKeys.v38265, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38346, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38270, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove78), (EN.Certificate.SharedKeys.v38348, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38392, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38443, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32338, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38491, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38504, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38603, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38515, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove74), (EN.Certificate.SharedKeys.v38605, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38658, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38719, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-64329) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00596, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01523, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (EN.Certificate.SharedKeys.v01776, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove118), (EN.Certificate.SharedKeys.v02788, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v03336, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v02934, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03467, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (EN.Certificate.SharedKeys.v03524, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03703, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2060803) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00586, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v01660, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove140), (EN.Certificate.SharedKeys.v01776, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove118), (EN.Certificate.SharedKeys.v03022, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03336, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03061, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03467, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (EN.Certificate.SharedKeys.v03604, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03703, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-804511) 8388608, #[(⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00577, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02254, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove126), (EN.Certificate.SharedKeys.v02934, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03061, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove127), (EN.Certificate.SharedKeys.v03467, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (EN.Certificate.SharedKeys.v03099, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03524, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03604, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03703, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3561735) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00580, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove125), (EN.Certificate.SharedKeys.v02031, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove130), (EN.Certificate.SharedKeys.v02788, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v03022, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove131), (EN.Certificate.SharedKeys.v03336, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03099, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove128), (EN.Certificate.SharedKeys.v03524, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03604, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove129), (EN.Certificate.SharedKeys.v03703, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-330457) 33554432, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02241, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v08649, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove82), (EN.Certificate.SharedKeys.v12435, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v09950, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v10013, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12737, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v11050, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13445, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v12751, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove106), (EN.Certificate.SharedKeys.v13005, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13619, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13822, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14039, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (127121) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02250, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05306, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove91), (EN.Certificate.SharedKeys.v06614, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v07531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v09076, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09299, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v12102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12224, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v09950, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove84), (EN.Certificate.SharedKeys.v12712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v11050, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13445, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v14039, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-487799) 33554432, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02246, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05404, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove103), (EN.Certificate.SharedKeys.v06649, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v07531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove93), (EN.Certificate.SharedKeys.v09076, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v08888, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09346, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12224, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v10013, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove86), (EN.Certificate.SharedKeys.v12737, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v11050, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove88), (EN.Certificate.SharedKeys.v13445, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13619, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13822, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14039, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2027877) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02255, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v04632, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove137), (EN.Certificate.SharedKeys.v06614, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove92), (EN.Certificate.SharedKeys.v06649, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove96), (EN.Certificate.SharedKeys.v09076, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove94), (EN.Certificate.SharedKeys.v06767, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v09299, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v09346, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12224, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12435, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove132), (EN.Certificate.SharedKeys.v12712, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove85), (EN.Certificate.SharedKeys.v12737, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove87), (EN.Certificate.SharedKeys.v13445, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove89), (EN.Certificate.SharedKeys.v13005, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13822, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (929777) 67108864, #[(⟨5, 187, 5, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02243, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove0), (EN.Certificate.SharedKeys.v05823, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove107), (EN.Certificate.SharedKeys.v06767, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove2), (EN.Certificate.SharedKeys.v08804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove3), (EN.Certificate.SharedKeys.v09299, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove4), (EN.Certificate.SharedKeys.v08888, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove5), (EN.Certificate.SharedKeys.v09346, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove6), (EN.Certificate.SharedKeys.v12102, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove7), (EN.Certificate.SharedKeys.v12224, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove8), (EN.Certificate.SharedKeys.v12751, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove106), (EN.Certificate.SharedKeys.v13005, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove10), (EN.Certificate.SharedKeys.v13600, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove11), (EN.Certificate.SharedKeys.v13803, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove12), (EN.Certificate.SharedKeys.v13619, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove13), (EN.Certificate.SharedKeys.v13822, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove14), (EN.Certificate.SharedKeys.v14039, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove15), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1854481) 67108864, #[(⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08649, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v17784, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove18), (EN.Certificate.SharedKeys.v19540, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v19549, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20951, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v22707, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v26763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v26770, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v30772, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v22903, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v27010, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v31008, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v30449, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v36816, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v32045, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v32182, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v32195, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v33145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v38143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v38170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v38180, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v38231, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38252, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38347, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38352, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38444, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38492, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38604, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38609, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (3049507) 67108864, #[(⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08648, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18134, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove51), (EN.Certificate.SharedKeys.v19540, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove19), (EN.Certificate.SharedKeys.v20024, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20951, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24728, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v28124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30772, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26514, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v26998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v30880, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31008, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34737, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v37871, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32182, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v29691, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32259, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v37025, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38231, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38347, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38444, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38604, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (124809) 67108864, #[(⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08647, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v18154, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove105), (EN.Certificate.SharedKeys.v19549, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove20), (EN.Certificate.SharedKeys.v20024, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove52), (EN.Certificate.SharedKeys.v20951, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove21), (EN.Certificate.SharedKeys.v24755, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26770, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30772, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v26536, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27010, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30880, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31008, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v34746, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36816, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37871, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v27552, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32195, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29691, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38180, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37025, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38231, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v38286, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38352, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38444, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v38531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38609, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4991699) 67108864, #[(⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08646, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21665, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove67), (EN.Certificate.SharedKeys.v22707, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove22), (EN.Certificate.SharedKeys.v24728, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove53), (EN.Certificate.SharedKeys.v26763, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove23), (EN.Certificate.SharedKeys.v24755, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove68), (EN.Certificate.SharedKeys.v26770, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove24), (EN.Certificate.SharedKeys.v28124, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove54), (EN.Certificate.SharedKeys.v30772, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove25), (EN.Certificate.SharedKeys.v25075, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30449, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34737, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34746, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36816, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37871, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v23545, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32259, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38180, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37025, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38231, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v32363, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38492, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38604, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38609, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3771795) 67108864, #[(⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08645, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v21903, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove75), (EN.Certificate.SharedKeys.v22903, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove26), (EN.Certificate.SharedKeys.v26514, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove55), (EN.Certificate.SharedKeys.v26998, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove27), (EN.Certificate.SharedKeys.v26536, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove76), (EN.Certificate.SharedKeys.v27010, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove109), (EN.Certificate.SharedKeys.v30880, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove56), (EN.Certificate.SharedKeys.v31008, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove29), (EN.Certificate.SharedKeys.v25075, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove69), (EN.Certificate.SharedKeys.v30449, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove30), (EN.Certificate.SharedKeys.v34737, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove57), (EN.Certificate.SharedKeys.v36804, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove31), (EN.Certificate.SharedKeys.v34746, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove70), (EN.Certificate.SharedKeys.v36816, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove32), (EN.Certificate.SharedKeys.v37871, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove58), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove33), (EN.Certificate.SharedKeys.v31299, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (EN.Certificate.SharedKeys.v38252, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38347, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38286, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38352, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38444, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32363, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38492, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38604, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38609, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-107581) 2097152, #[(⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08644, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove17), (EN.Certificate.SharedKeys.v22676, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove79), (EN.Certificate.SharedKeys.v32045, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove34), (EN.Certificate.SharedKeys.v27527, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove59), (EN.Certificate.SharedKeys.v32182, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove35), (EN.Certificate.SharedKeys.v27552, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove80), (EN.Certificate.SharedKeys.v32195, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove36), (EN.Certificate.SharedKeys.v29691, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove60), (EN.Certificate.SharedKeys.v33145, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove37), (EN.Certificate.SharedKeys.v23545, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove71), (EN.Certificate.SharedKeys.v38143, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove97), (EN.Certificate.SharedKeys.v32259, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove61), (EN.Certificate.SharedKeys.v38170, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove98), (EN.Certificate.SharedKeys.v32264, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove72), (EN.Certificate.SharedKeys.v38180, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove99), (EN.Certificate.SharedKeys.v37025, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove62), (EN.Certificate.SharedKeys.v38231, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove41), (EN.Certificate.SharedKeys.v31299, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove81), (EN.Certificate.SharedKeys.v38252, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove42), (EN.Certificate.SharedKeys.v38283, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove63), (EN.Certificate.SharedKeys.v38347, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove43), (EN.Certificate.SharedKeys.v38286, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove113), (EN.Certificate.SharedKeys.v38352, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove44), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove64), (EN.Certificate.SharedKeys.v38444, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove45), (EN.Certificate.SharedKeys.v32363, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove73), (EN.Certificate.SharedKeys.v38492, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove46), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove65), (EN.Certificate.SharedKeys.v38604, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove47), (EN.Certificate.SharedKeys.v38531, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove112), (EN.Certificate.SharedKeys.v38609, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove48), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove66), (EN.Certificate.SharedKeys.v38720, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-989543) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00645, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove116), (EN.Certificate.SharedKeys.v01581, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove117), (EN.Certificate.SharedKeys.v01808, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove118), (EN.Certificate.SharedKeys.v02864, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove142), (EN.Certificate.SharedKeys.v03394, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove120), (EN.Certificate.SharedKeys.v03010, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove143), (EN.Certificate.SharedKeys.v03483, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove122), (EN.Certificate.SharedKeys.v03567, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove144), (EN.Certificate.SharedKeys.v03731, EN.Certificate.ReplayDegreeMaskMoves.Rows10176.maskMove124)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-989543) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10352
end
