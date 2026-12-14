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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09984
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751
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
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759
public import ENReplay.Keys.P018
public import ENReplay.Keys.P034

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3001729) 67108864, #[(⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03222, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove68), (EN.Certificate.SharedKeys.v09092, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove99), (EN.Certificate.SharedKeys.v12832, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove89), (EN.Certificate.SharedKeys.v12962, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove95), (EN.Certificate.SharedKeys.v14493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove122), (EN.Certificate.SharedKeys.v11200, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove98), (EN.Certificate.SharedKeys.v14721, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove91), (EN.Certificate.SharedKeys.v14859, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove111), (EN.Certificate.SharedKeys.v15198, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove92), (EN.Certificate.SharedKeys.v11202, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove77), (EN.Certificate.SharedKeys.v14725, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove78), (EN.Certificate.SharedKeys.v14861, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove79), (EN.Certificate.SharedKeys.v15201, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove121), (EN.Certificate.SharedKeys.v11826, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove81), (EN.Certificate.SharedKeys.v15487, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove82), (EN.Certificate.SharedKeys.v15508, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove110), (EN.Certificate.SharedKeys.v15679, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove84)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1217119) 33554432, #[(⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08471, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v17718, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove62), (EN.Certificate.SharedKeys.v19188, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove2), (EN.Certificate.SharedKeys.v19197, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove63), (EN.Certificate.SharedKeys.v20880, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove4), (EN.Certificate.SharedKeys.v19257, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove35), (EN.Certificate.SharedKeys.v26267, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove6), (EN.Certificate.SharedKeys.v26281, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove37), (EN.Certificate.SharedKeys.v30393, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove8), (EN.Certificate.SharedKeys.v19284, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove51), (EN.Certificate.SharedKeys.v26361, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove10), (EN.Certificate.SharedKeys.v26376, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove53), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove12), (EN.Certificate.SharedKeys.v20912, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove39), (EN.Certificate.SharedKeys.v30703, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove14), (EN.Certificate.SharedKeys.v30707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove41), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove16), (EN.Certificate.SharedKeys.v32540, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove59), (EN.Certificate.SharedKeys.v32738, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove18), (EN.Certificate.SharedKeys.v32759, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove61), (EN.Certificate.SharedKeys.v33861, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove20), (EN.Certificate.SharedKeys.v35041, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove43), (EN.Certificate.SharedKeys.v37199, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove22), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove45), (EN.Certificate.SharedKeys.v37543, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove24), (EN.Certificate.SharedKeys.v35078, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove55), (EN.Certificate.SharedKeys.v37384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove26), (EN.Certificate.SharedKeys.v37391, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove57), (EN.Certificate.SharedKeys.v37598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove28), (EN.Certificate.SharedKeys.v35821, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove47), (EN.Certificate.SharedKeys.v37692, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37695, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove49), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-223415) 33554432, #[(⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08470, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v18484, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove1), (EN.Certificate.SharedKeys.v19188, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove2), (EN.Certificate.SharedKeys.v20376, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove3), (EN.Certificate.SharedKeys.v20880, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove4), (EN.Certificate.SharedKeys.v25823, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove5), (EN.Certificate.SharedKeys.v26267, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove6), (EN.Certificate.SharedKeys.v28946, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove7), (EN.Certificate.SharedKeys.v30393, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove8), (EN.Certificate.SharedKeys.v25899, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove9), (EN.Certificate.SharedKeys.v26361, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove10), (EN.Certificate.SharedKeys.v30474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove11), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove12), (EN.Certificate.SharedKeys.v30575, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove13), (EN.Certificate.SharedKeys.v30703, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove14), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove15), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove16), (EN.Certificate.SharedKeys.v28681, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove17), (EN.Certificate.SharedKeys.v32738, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove18), (EN.Certificate.SharedKeys.v29931, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove19), (EN.Certificate.SharedKeys.v33861, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove20), (EN.Certificate.SharedKeys.v37115, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove64), (EN.Certificate.SharedKeys.v37199, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove22), (EN.Certificate.SharedKeys.v37508, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove65), (EN.Certificate.SharedKeys.v37543, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove24), (EN.Certificate.SharedKeys.v37306, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove25), (EN.Certificate.SharedKeys.v37384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove26), (EN.Certificate.SharedKeys.v37567, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove27), (EN.Certificate.SharedKeys.v37598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove28), (EN.Certificate.SharedKeys.v37641, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove105), (EN.Certificate.SharedKeys.v37692, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove31), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (717077) 67108864, #[(⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08469, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v18511, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove66), (EN.Certificate.SharedKeys.v19197, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove63), (EN.Certificate.SharedKeys.v20376, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove3), (EN.Certificate.SharedKeys.v20880, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove4), (EN.Certificate.SharedKeys.v25837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove36), (EN.Certificate.SharedKeys.v26281, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove37), (EN.Certificate.SharedKeys.v28946, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove7), (EN.Certificate.SharedKeys.v30393, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove8), (EN.Certificate.SharedKeys.v25914, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove52), (EN.Certificate.SharedKeys.v26376, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove53), (EN.Certificate.SharedKeys.v30474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove11), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove12), (EN.Certificate.SharedKeys.v30582, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove40), (EN.Certificate.SharedKeys.v30707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove41), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove15), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove16), (EN.Certificate.SharedKeys.v28699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove60), (EN.Certificate.SharedKeys.v32759, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove61), (EN.Certificate.SharedKeys.v29931, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove19), (EN.Certificate.SharedKeys.v33861, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove20), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove102), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove45), (EN.Certificate.SharedKeys.v37508, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove65), (EN.Certificate.SharedKeys.v37543, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove24), (EN.Certificate.SharedKeys.v37313, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove56), (EN.Certificate.SharedKeys.v37391, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove57), (EN.Certificate.SharedKeys.v37567, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove27), (EN.Certificate.SharedKeys.v37598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove28), (EN.Certificate.SharedKeys.v37644, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove48), (EN.Certificate.SharedKeys.v37695, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove49), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove31), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1916847) 33554432, #[(⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08468, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v18857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove34), (EN.Certificate.SharedKeys.v19257, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove35), (EN.Certificate.SharedKeys.v25823, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove5), (EN.Certificate.SharedKeys.v26267, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove6), (EN.Certificate.SharedKeys.v25837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove36), (EN.Certificate.SharedKeys.v26281, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove37), (EN.Certificate.SharedKeys.v28946, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove7), (EN.Certificate.SharedKeys.v30393, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove8), (EN.Certificate.SharedKeys.v20853, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove38), (EN.Certificate.SharedKeys.v20912, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove39), (EN.Certificate.SharedKeys.v30575, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove13), (EN.Certificate.SharedKeys.v30703, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove14), (EN.Certificate.SharedKeys.v30582, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove40), (EN.Certificate.SharedKeys.v30707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove41), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove15), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove16), (EN.Certificate.SharedKeys.v34923, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove42), (EN.Certificate.SharedKeys.v35041, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove43), (EN.Certificate.SharedKeys.v37115, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove64), (EN.Certificate.SharedKeys.v37199, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove22), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove102), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove45), (EN.Certificate.SharedKeys.v37508, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove65), (EN.Certificate.SharedKeys.v37543, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove24), (EN.Certificate.SharedKeys.v35722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove46), (EN.Certificate.SharedKeys.v35821, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove47), (EN.Certificate.SharedKeys.v37641, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove105), (EN.Certificate.SharedKeys.v37692, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37644, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove48), (EN.Certificate.SharedKeys.v37695, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove49), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove31), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (4171371) 67108864, #[(⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08467, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v18877, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove50), (EN.Certificate.SharedKeys.v19284, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove51), (EN.Certificate.SharedKeys.v25899, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove9), (EN.Certificate.SharedKeys.v26361, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove10), (EN.Certificate.SharedKeys.v25914, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove52), (EN.Certificate.SharedKeys.v26376, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove53), (EN.Certificate.SharedKeys.v30474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove11), (EN.Certificate.SharedKeys.v30622, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove12), (EN.Certificate.SharedKeys.v20853, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove38), (EN.Certificate.SharedKeys.v20912, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove39), (EN.Certificate.SharedKeys.v30575, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove13), (EN.Certificate.SharedKeys.v30703, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove14), (EN.Certificate.SharedKeys.v30582, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove40), (EN.Certificate.SharedKeys.v30707, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove41), (EN.Certificate.SharedKeys.v36907, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove15), (EN.Certificate.SharedKeys.v36962, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove16), (EN.Certificate.SharedKeys.v34952, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove54), (EN.Certificate.SharedKeys.v35078, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove55), (EN.Certificate.SharedKeys.v37306, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove25), (EN.Certificate.SharedKeys.v37384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove26), (EN.Certificate.SharedKeys.v37313, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove56), (EN.Certificate.SharedKeys.v37391, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove57), (EN.Certificate.SharedKeys.v37567, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove27), (EN.Certificate.SharedKeys.v37598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove28), (EN.Certificate.SharedKeys.v35722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove46), (EN.Certificate.SharedKeys.v35821, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove47), (EN.Certificate.SharedKeys.v37641, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove105), (EN.Certificate.SharedKeys.v37692, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37644, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove48), (EN.Certificate.SharedKeys.v37695, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove49), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove31), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (312163) 8388608, #[(⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08466, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v28090, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove58), (EN.Certificate.SharedKeys.v32540, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove59), (EN.Certificate.SharedKeys.v28681, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove17), (EN.Certificate.SharedKeys.v32738, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove18), (EN.Certificate.SharedKeys.v28699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove60), (EN.Certificate.SharedKeys.v32759, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove61), (EN.Certificate.SharedKeys.v29931, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove19), (EN.Certificate.SharedKeys.v33861, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove20), (EN.Certificate.SharedKeys.v34923, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove42), (EN.Certificate.SharedKeys.v35041, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove43), (EN.Certificate.SharedKeys.v37115, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove64), (EN.Certificate.SharedKeys.v37199, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove22), (EN.Certificate.SharedKeys.v37125, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove102), (EN.Certificate.SharedKeys.v37204, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove45), (EN.Certificate.SharedKeys.v37508, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove65), (EN.Certificate.SharedKeys.v37543, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove24), (EN.Certificate.SharedKeys.v34952, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove54), (EN.Certificate.SharedKeys.v35078, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove55), (EN.Certificate.SharedKeys.v37306, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove25), (EN.Certificate.SharedKeys.v37384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove26), (EN.Certificate.SharedKeys.v37313, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove56), (EN.Certificate.SharedKeys.v37391, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove57), (EN.Certificate.SharedKeys.v37567, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove27), (EN.Certificate.SharedKeys.v37598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove28), (EN.Certificate.SharedKeys.v35722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove46), (EN.Certificate.SharedKeys.v35821, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove47), (EN.Certificate.SharedKeys.v37641, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove105), (EN.Certificate.SharedKeys.v37692, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37644, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove48), (EN.Certificate.SharedKeys.v37695, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove49), (EN.Certificate.SharedKeys.v37749, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove31), (EN.Certificate.SharedKeys.v37814, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1831671) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1751, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03239, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove68), (EN.Certificate.SharedKeys.v08477, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove69), (EN.Certificate.SharedKeys.v10577, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove70), (EN.Certificate.SharedKeys.v10577, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove71), (EN.Certificate.SharedKeys.v11586, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove72), (EN.Certificate.SharedKeys.v11075, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove73), (EN.Certificate.SharedKeys.v13949, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove74), (EN.Certificate.SharedKeys.v13949, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove75), (EN.Certificate.SharedKeys.v14381, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove76), (EN.Certificate.SharedKeys.v11208, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove77), (EN.Certificate.SharedKeys.v14764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove78), (EN.Certificate.SharedKeys.v14764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove79), (EN.Certificate.SharedKeys.v15213, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove121), (EN.Certificate.SharedKeys.v11831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove81), (EN.Certificate.SharedKeys.v15502, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove82), (EN.Certificate.SharedKeys.v15502, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove110), (EN.Certificate.SharedKeys.v15685, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove84)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-817887) 33554432, #[(⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03243, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove107), (EN.Certificate.SharedKeys.v06732, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove85), (EN.Certificate.SharedKeys.v08121, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove86), (EN.Certificate.SharedKeys.v10575, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove87), (EN.Certificate.SharedKeys.v11585, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove88), (EN.Certificate.SharedKeys.v10577, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove70), (EN.Certificate.SharedKeys.v11586, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove72), (EN.Certificate.SharedKeys.v13949, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove74), (EN.Certificate.SharedKeys.v14381, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove76), (EN.Certificate.SharedKeys.v12851, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove89), (EN.Certificate.SharedKeys.v14509, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove122), (EN.Certificate.SharedKeys.v14760, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove91), (EN.Certificate.SharedKeys.v15210, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove92), (EN.Certificate.SharedKeys.v14764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove78), (EN.Certificate.SharedKeys.v15213, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove121), (EN.Certificate.SharedKeys.v15502, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove82), (EN.Certificate.SharedKeys.v15685, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove84)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-817887) 33554432, #[(⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1827959) 33554432, #[(⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03240, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove68), (EN.Certificate.SharedKeys.v08475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove97), (EN.Certificate.SharedKeys.v10575, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove87), (EN.Certificate.SharedKeys.v10575, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove94), (EN.Certificate.SharedKeys.v11585, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove88), (EN.Certificate.SharedKeys.v11075, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove73), (EN.Certificate.SharedKeys.v13949, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove74), (EN.Certificate.SharedKeys.v13949, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove75), (EN.Certificate.SharedKeys.v14381, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove76), (EN.Certificate.SharedKeys.v11206, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove98), (EN.Certificate.SharedKeys.v14760, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove91), (EN.Certificate.SharedKeys.v14760, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove111), (EN.Certificate.SharedKeys.v15210, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove92), (EN.Certificate.SharedKeys.v11831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove81), (EN.Certificate.SharedKeys.v15502, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove82), (EN.Certificate.SharedKeys.v15502, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove110), (EN.Certificate.SharedKeys.v15685, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove84)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1108521) 67108864, #[(⟨5, 254, 3, 6, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03238, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove68), (EN.Certificate.SharedKeys.v09097, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove99), (EN.Certificate.SharedKeys.v12851, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove89), (EN.Certificate.SharedKeys.v12851, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove95), (EN.Certificate.SharedKeys.v14509, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove122), (EN.Certificate.SharedKeys.v11206, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove98), (EN.Certificate.SharedKeys.v14760, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove91), (EN.Certificate.SharedKeys.v14760, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove111), (EN.Certificate.SharedKeys.v15210, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove92), (EN.Certificate.SharedKeys.v11208, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove77), (EN.Certificate.SharedKeys.v14764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove78), (EN.Certificate.SharedKeys.v14764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove79), (EN.Certificate.SharedKeys.v15213, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove121), (EN.Certificate.SharedKeys.v11831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove81), (EN.Certificate.SharedKeys.v15502, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove82), (EN.Certificate.SharedKeys.v15502, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove110), (EN.Certificate.SharedKeys.v15685, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove84)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-596673) 16777216, #[(⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112119, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08477, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v17719, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove62), (EN.Certificate.SharedKeys.v19191, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove2), (EN.Certificate.SharedKeys.v19191, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove63), (EN.Certificate.SharedKeys.v20881, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove4), (EN.Certificate.SharedKeys.v19258, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove35), (EN.Certificate.SharedKeys.v26271, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove6), (EN.Certificate.SharedKeys.v26271, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove37), (EN.Certificate.SharedKeys.v30394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove8), (EN.Certificate.SharedKeys.v19285, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove51), (EN.Certificate.SharedKeys.v26364, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove10), (EN.Certificate.SharedKeys.v26364, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove53), (EN.Certificate.SharedKeys.v30624, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove12), (EN.Certificate.SharedKeys.v20913, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove39), (EN.Certificate.SharedKeys.v30705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove14), (EN.Certificate.SharedKeys.v30705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove41), (EN.Certificate.SharedKeys.v36963, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove16), (EN.Certificate.SharedKeys.v32541, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove59), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove18), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove61), (EN.Certificate.SharedKeys.v33862, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove20), (EN.Certificate.SharedKeys.v35042, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove43), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove22), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove45), (EN.Certificate.SharedKeys.v37544, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove24), (EN.Certificate.SharedKeys.v35079, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove55), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove26), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove57), (EN.Certificate.SharedKeys.v37600, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove28), (EN.Certificate.SharedKeys.v35822, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove47), (EN.Certificate.SharedKeys.v37694, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37694, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove123), (EN.Certificate.SharedKeys.v37815, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (161037) 8388608, #[(⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08476, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove0), (EN.Certificate.SharedKeys.v18490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove1), (EN.Certificate.SharedKeys.v19191, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove2), (EN.Certificate.SharedKeys.v20378, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove3), (EN.Certificate.SharedKeys.v20881, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove4), (EN.Certificate.SharedKeys.v25827, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove5), (EN.Certificate.SharedKeys.v26271, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove6), (EN.Certificate.SharedKeys.v28947, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove7), (EN.Certificate.SharedKeys.v30394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove8), (EN.Certificate.SharedKeys.v25902, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove9), (EN.Certificate.SharedKeys.v26364, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove10), (EN.Certificate.SharedKeys.v30477, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove11), (EN.Certificate.SharedKeys.v30624, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove12), (EN.Certificate.SharedKeys.v30577, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove13), (EN.Certificate.SharedKeys.v30705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove14), (EN.Certificate.SharedKeys.v36908, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove15), (EN.Certificate.SharedKeys.v36963, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove16), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove17), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove18), (EN.Certificate.SharedKeys.v29932, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove19), (EN.Certificate.SharedKeys.v33862, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove20), (EN.Certificate.SharedKeys.v37117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove64), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove22), (EN.Certificate.SharedKeys.v37509, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove65), (EN.Certificate.SharedKeys.v37544, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove24), (EN.Certificate.SharedKeys.v37308, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove25), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove26), (EN.Certificate.SharedKeys.v37569, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove27), (EN.Certificate.SharedKeys.v37600, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove28), (EN.Certificate.SharedKeys.v37643, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove105), (EN.Certificate.SharedKeys.v37694, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37750, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove31), (EN.Certificate.SharedKeys.v37815, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (161037) 8388608, #[(⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2447405) 33554432, #[(⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08475, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v18858, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove34), (EN.Certificate.SharedKeys.v19258, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove35), (EN.Certificate.SharedKeys.v25827, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove5), (EN.Certificate.SharedKeys.v26271, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove6), (EN.Certificate.SharedKeys.v25827, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove36), (EN.Certificate.SharedKeys.v26271, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove37), (EN.Certificate.SharedKeys.v28947, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove7), (EN.Certificate.SharedKeys.v30394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove8), (EN.Certificate.SharedKeys.v20854, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove38), (EN.Certificate.SharedKeys.v20913, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove39), (EN.Certificate.SharedKeys.v30577, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove13), (EN.Certificate.SharedKeys.v30705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove14), (EN.Certificate.SharedKeys.v30577, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove40), (EN.Certificate.SharedKeys.v30705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove41), (EN.Certificate.SharedKeys.v36908, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove15), (EN.Certificate.SharedKeys.v36963, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove16), (EN.Certificate.SharedKeys.v34924, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove42), (EN.Certificate.SharedKeys.v35042, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove43), (EN.Certificate.SharedKeys.v37117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove64), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove22), (EN.Certificate.SharedKeys.v37117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove102), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove45), (EN.Certificate.SharedKeys.v37509, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove65), (EN.Certificate.SharedKeys.v37544, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove24), (EN.Certificate.SharedKeys.v35723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove46), (EN.Certificate.SharedKeys.v35822, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove47), (EN.Certificate.SharedKeys.v37643, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove105), (EN.Certificate.SharedKeys.v37694, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37643, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove124), (EN.Certificate.SharedKeys.v37694, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove123), (EN.Certificate.SharedKeys.v37750, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove31), (EN.Certificate.SharedKeys.v37815, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1848851) 67108864, #[(⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08474, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v18878, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove50), (EN.Certificate.SharedKeys.v19285, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove51), (EN.Certificate.SharedKeys.v25902, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove9), (EN.Certificate.SharedKeys.v26364, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove10), (EN.Certificate.SharedKeys.v25902, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove52), (EN.Certificate.SharedKeys.v26364, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove53), (EN.Certificate.SharedKeys.v30477, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove11), (EN.Certificate.SharedKeys.v30624, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove12), (EN.Certificate.SharedKeys.v20854, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove38), (EN.Certificate.SharedKeys.v20913, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove39), (EN.Certificate.SharedKeys.v30577, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove13), (EN.Certificate.SharedKeys.v30705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove14), (EN.Certificate.SharedKeys.v30577, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove40), (EN.Certificate.SharedKeys.v30705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove41), (EN.Certificate.SharedKeys.v36908, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove15), (EN.Certificate.SharedKeys.v36963, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove16), (EN.Certificate.SharedKeys.v34953, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove54), (EN.Certificate.SharedKeys.v35079, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove55), (EN.Certificate.SharedKeys.v37308, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove25), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove26), (EN.Certificate.SharedKeys.v37308, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove56), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove57), (EN.Certificate.SharedKeys.v37569, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove27), (EN.Certificate.SharedKeys.v37600, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove28), (EN.Certificate.SharedKeys.v35723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove46), (EN.Certificate.SharedKeys.v35822, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove47), (EN.Certificate.SharedKeys.v37643, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove105), (EN.Certificate.SharedKeys.v37694, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37643, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove124), (EN.Certificate.SharedKeys.v37694, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove123), (EN.Certificate.SharedKeys.v37750, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove31), (EN.Certificate.SharedKeys.v37815, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3251245) 67108864, #[(⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112118, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08473, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove33), (EN.Certificate.SharedKeys.v28091, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove58), (EN.Certificate.SharedKeys.v32541, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove59), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove17), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove18), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove60), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove61), (EN.Certificate.SharedKeys.v29932, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove19), (EN.Certificate.SharedKeys.v33862, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove20), (EN.Certificate.SharedKeys.v34924, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove42), (EN.Certificate.SharedKeys.v35042, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove43), (EN.Certificate.SharedKeys.v37117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove64), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove22), (EN.Certificate.SharedKeys.v37117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove102), (EN.Certificate.SharedKeys.v37201, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove45), (EN.Certificate.SharedKeys.v37509, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove65), (EN.Certificate.SharedKeys.v37544, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove24), (EN.Certificate.SharedKeys.v34953, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove54), (EN.Certificate.SharedKeys.v35079, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove55), (EN.Certificate.SharedKeys.v37308, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove25), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove26), (EN.Certificate.SharedKeys.v37308, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove56), (EN.Certificate.SharedKeys.v37386, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove57), (EN.Certificate.SharedKeys.v37569, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove27), (EN.Certificate.SharedKeys.v37600, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove28), (EN.Certificate.SharedKeys.v35723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove46), (EN.Certificate.SharedKeys.v35822, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove47), (EN.Certificate.SharedKeys.v37643, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove105), (EN.Certificate.SharedKeys.v37694, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove104), (EN.Certificate.SharedKeys.v37643, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove124), (EN.Certificate.SharedKeys.v37694, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove123), (EN.Certificate.SharedKeys.v37750, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove31), (EN.Certificate.SharedKeys.v37815, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-287359) 16777216, #[(⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03535, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v08483, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v11261, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11306, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11836, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v11346, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v14961, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11346, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v14961, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v11863, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15570, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-315659) 67108864, #[(⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03534, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09182, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11261, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11484, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11836, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13665, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove145), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13665, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15242, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15570, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove149), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-686015) 67108864, #[(⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03533, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09302, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (EN.Certificate.SharedKeys.v11306, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11484, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11836, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13806, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove151), (EN.Certificate.SharedKeys.v14961, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove145), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13806, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (EN.Certificate.SharedKeys.v14961, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15254, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove153), (EN.Certificate.SharedKeys.v15613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove149), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-674213) 67108864, #[(⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove154), (EN.Certificate.SharedKeys.v09323, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove155), (EN.Certificate.SharedKeys.v11346, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v13665, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v13806, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove151), (EN.Certificate.SharedKeys.v14961, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove145), (EN.Certificate.SharedKeys.v15514, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11599, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove156), (EN.Certificate.SharedKeys.v11863, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15242, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15570, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15254, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove153), (EN.Certificate.SharedKeys.v15613, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove149), (EN.Certificate.SharedKeys.v15837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-674213) 67108864, #[(⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3515449) 67108864, #[(⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08483, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17720, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19293, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19301, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20914, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19308, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19308, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20920, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30720, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34700, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35087, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35096, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35825, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37449, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37461, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37761, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37449, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37461, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37761, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37774, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37782, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37836, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-65433) 4194304, #[(⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08482, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18886, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19293, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20914, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25920, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25920, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30597, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30720, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34961, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35087, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35825, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37449, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37696, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37761, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37449, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37696, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37761, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37709, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37774, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37816, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37836, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-259877) 16777216, #[(⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08481, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18893, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19301, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20857, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20914, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25931, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove206), (EN.Certificate.SharedKeys.v26394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25931, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30604, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34969, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35096, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35825, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37406, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37461, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37696, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37761, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37406, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37461, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37696, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37761, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37717, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37782, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37816, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37836, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-218651) 67108864, #[(⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08480, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove213), (EN.Certificate.SharedKeys.v18899, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove214), (EN.Certificate.SharedKeys.v19308, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v25920, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v25931, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove206), (EN.Certificate.SharedKeys.v26394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v20865, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove215), (EN.Certificate.SharedKeys.v20920, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30597, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30720, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30604, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36989, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34982, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37449, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37406, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37461, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37696, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37761, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35740, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37709, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37774, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37717, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37782, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37816, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37836, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-218651) 67108864, #[(⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-242109) 8388608, #[(⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08479, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34685, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34700, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34961, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35087, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34969, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35096, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35726, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35825, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34982, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37449, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37406, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37461, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37696, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37761, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34982, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35117, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37394, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37449, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37406, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37461, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37696, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37761, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35740, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37709, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37774, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37717, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37782, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37816, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37836, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03544 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-556399) 33554432, #[(⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03547, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v08488, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v11267, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11267, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11840, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v11352, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v14898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v14898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15519, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11352, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (EN.Certificate.SharedKeys.v14898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v14898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15519, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v11868, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15581, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15581, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15842, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03544 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-197987) 67108864, #[(⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03546, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove220), (EN.Certificate.SharedKeys.v09201, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11267, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11503, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11840, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15156, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove145), (EN.Certificate.SharedKeys.v15519, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v14898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15156, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15519, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15248, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove221), (EN.Certificate.SharedKeys.v15581, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15806, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove222), (EN.Certificate.SharedKeys.v15842, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-197987) 67108864, #[(⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03544 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-210201) 67108864, #[(⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03545, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove154), (EN.Certificate.SharedKeys.v09329, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove155), (EN.Certificate.SharedKeys.v11352, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v13705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v13705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove151), (EN.Certificate.SharedKeys.v14898, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15156, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove145), (EN.Certificate.SharedKeys.v15519, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11604, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove156), (EN.Certificate.SharedKeys.v11868, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15248, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove221), (EN.Certificate.SharedKeys.v15581, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15248, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove153), (EN.Certificate.SharedKeys.v15581, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15806, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove222), (EN.Certificate.SharedKeys.v15842, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-210201) 67108864, #[(⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-96423) 8388608, #[(⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08488, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17721, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19294, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19294, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20915, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19309, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19309, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20921, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36990, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34701, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35088, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35088, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35826, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35118, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37762, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35118, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37762, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35847, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37775, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37775, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-130821) 33554432, #[(⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08487, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove223), (EN.Certificate.SharedKeys.v18887, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19294, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20858, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20915, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25922, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30586, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25922, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30586, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36965, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36990, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34962, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35088, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35727, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35826, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37697, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37762, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37697, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37762, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37775, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37817, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-130821) 33554432, #[(⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-101005) 67108864, #[(⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08486, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove213), (EN.Certificate.SharedKeys.v18900, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove214), (EN.Certificate.SharedKeys.v19309, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v25922, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v25922, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove206), (EN.Certificate.SharedKeys.v26384, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30586, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v20866, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove215), (EN.Certificate.SharedKeys.v20921, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30598, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36965, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36990, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34983, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35118, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37697, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37762, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35741, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35847, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37775, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37775, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37817, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-101005) 67108864, #[(⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1748727) 67108864, #[(⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 111999, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 112126, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08485, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34686, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34701, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34962, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35088, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34962, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35088, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35727, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35826, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34983, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35118, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37697, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37762, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34983, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35118, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37450, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37697, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37762, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35741, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35847, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37775, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37710, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37775, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37817, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37837, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2190553) 67108864, #[(⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03560, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v08493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v11274, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11313, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v11274, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v14891, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11313, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v14966, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v11846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15847, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-151797) 16777216, #[(⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03559, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (EN.Certificate.SharedKeys.v09208, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11274, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11522, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13685, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14891, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15180, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove145), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15180, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove221), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove222), (EN.Certificate.SharedKeys.v15847, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-99371) 8388608, #[(⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03558, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (EN.Certificate.SharedKeys.v09309, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (EN.Certificate.SharedKeys.v11313, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11522, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (EN.Certificate.SharedKeys.v15180, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove145), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13812, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (EN.Certificate.SharedKeys.v14966, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove153), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove222), (EN.Certificate.SharedKeys.v15847, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-151797) 16777216, #[(⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03559, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (EN.Certificate.SharedKeys.v09208, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11274, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11522, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13685, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14891, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15180, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove145), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15180, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove221), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove222), (EN.Certificate.SharedKeys.v15847, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-99371) 8388608, #[(⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03558, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove225), (EN.Certificate.SharedKeys.v09309, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (EN.Certificate.SharedKeys.v11313, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11522, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11846, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove224), (EN.Certificate.SharedKeys.v15180, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove145), (EN.Certificate.SharedKeys.v15526, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13812, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (EN.Certificate.SharedKeys.v14966, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15187, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove153), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15811, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove222), (EN.Certificate.SharedKeys.v15847, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (672041) 67108864, #[(⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112639, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08493, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17722, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19295, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19302, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20916, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19295, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26383, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19302, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20916, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36991, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34703, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35091, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35099, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35091, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37451, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37452, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35099, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37452, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37462, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37838, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (392279) 33554432, #[(⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18888, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19295, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20859, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20916, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25921, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26383, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30587, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25923, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30587, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36966, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36991, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34964, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35091, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37396, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37451, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37698, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37452, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37698, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37818, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37838, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (210563) 33554432, #[(⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18894, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19302, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20859, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20916, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25923, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30587, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25932, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36966, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36991, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35099, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37452, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37698, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37407, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37462, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37818, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37838, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (392279) 33554432, #[(⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08492, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18888, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19295, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20859, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20916, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25921, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26383, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30587, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25923, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30587, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36966, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36991, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34964, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35091, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37396, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37451, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37698, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37452, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37698, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37818, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37838, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (210563) 33554432, #[(⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove229), (EN.Certificate.SharedKeys.v18894, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19302, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20859, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20916, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25923, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove230), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove227), (EN.Certificate.SharedKeys.v30587, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30712, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25932, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26395, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36966, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36991, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35099, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37452, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37698, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37407, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37462, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37818, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37838, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-321269) 33554432, #[(⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08490, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34688, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34703, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34964, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35091, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35099, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34964, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35091, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37396, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37451, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove231), (EN.Certificate.SharedKeys.v37452, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove228), (EN.Certificate.SharedKeys.v37698, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35099, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37452, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37407, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37462, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35829, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37698, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37763, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37699, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37764, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37818, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37838, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-83945) 16777216, #[(⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08499, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19297, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19304, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20917, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19311, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19311, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20922, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34702, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35090, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35098, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35828, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35112, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37453, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37463, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37765, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35112, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37453, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37463, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37765, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35842, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37776, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37783, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37839, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-121815) 33554432, #[(⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08498, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18889, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19297, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20917, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25924, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25924, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30599, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34963, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35090, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35828, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37398, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37453, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37700, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37765, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37398, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37453, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37700, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37765, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37776, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37819, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37839, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-13415) 8388608, #[(⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08497, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18895, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove205), (EN.Certificate.SharedKeys.v19304, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20860, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20917, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25933, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove206), (EN.Certificate.SharedKeys.v26397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25933, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove207), (EN.Certificate.SharedKeys.v26397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30605, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34970, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35098, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35828, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37408, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37463, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37700, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37765, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37408, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37463, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37700, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37765, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37718, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37783, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37819, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37839, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (124379) 33554432, #[(⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08496, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove213), (EN.Certificate.SharedKeys.v18901, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove214), (EN.Certificate.SharedKeys.v19311, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v25924, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v25933, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove206), (EN.Certificate.SharedKeys.v26397, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v20867, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove215), (EN.Certificate.SharedKeys.v20922, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30599, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30723, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30605, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove208), (EN.Certificate.SharedKeys.v30729, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36992, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34977, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35112, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37398, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37453, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37408, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37463, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37700, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37765, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35736, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35842, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37776, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37718, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37783, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37819, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37839, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (124379) 33554432, #[(⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-682293) 33554432, #[(⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111998, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08495, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v34687, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove218), (EN.Certificate.SharedKeys.v34702, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v34963, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35090, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v34970, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove209), (EN.Certificate.SharedKeys.v35098, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35728, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35828, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v34977, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove216), (EN.Certificate.SharedKeys.v35112, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37398, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37453, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37408, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove210), (EN.Certificate.SharedKeys.v37463, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37700, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37765, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v34977, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove219), (EN.Certificate.SharedKeys.v35112, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37398, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37453, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37408, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove211), (EN.Certificate.SharedKeys.v37463, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37700, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37765, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35736, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove217), (EN.Certificate.SharedKeys.v35842, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37711, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37776, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37718, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove212), (EN.Certificate.SharedKeys.v37783, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37819, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37839, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1594621) 67108864, #[(⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03581, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v08506, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v11287, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11339, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11852, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v11366, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v14919, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15001, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11387, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (EN.Certificate.SharedKeys.v14926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15015, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15545, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v11874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15626, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-762205) 67108864, #[(⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03580, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09189, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove142), (EN.Certificate.SharedKeys.v11287, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove127), (EN.Certificate.SharedKeys.v11491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11852, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13632, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14919, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v15135, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13672, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v14926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v15149, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15545, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15179, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove233), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1201289) 67108864, #[(⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03579, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09316, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove150), (EN.Certificate.SharedKeys.v11339, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove128), (EN.Certificate.SharedKeys.v11491, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove143), (EN.Certificate.SharedKeys.v11852, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove129), (EN.Certificate.SharedKeys.v13759, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (EN.Certificate.SharedKeys.v15001, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15135, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v13818, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (EN.Certificate.SharedKeys.v15015, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15149, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15545, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v15236, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15626, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove233), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-433717) 33554432, #[(⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03578, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09249, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove155), (EN.Certificate.SharedKeys.v11366, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove130), (EN.Certificate.SharedKeys.v13632, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove144), (EN.Certificate.SharedKeys.v14919, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove131), (EN.Certificate.SharedKeys.v13759, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove226), (EN.Certificate.SharedKeys.v15001, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove132), (EN.Certificate.SharedKeys.v15135, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove232), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove133), (EN.Certificate.SharedKeys.v11567, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove156), (EN.Certificate.SharedKeys.v11874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15179, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15236, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15626, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove233), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1513185) 67108864, #[(⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03577, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove125), (EN.Certificate.SharedKeys.v09336, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove235), (EN.Certificate.SharedKeys.v11387, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove134), (EN.Certificate.SharedKeys.v13672, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove146), (EN.Certificate.SharedKeys.v14926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove135), (EN.Certificate.SharedKeys.v13818, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove152), (EN.Certificate.SharedKeys.v15015, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove136), (EN.Certificate.SharedKeys.v15149, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove147), (EN.Certificate.SharedKeys.v15545, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove137), (EN.Certificate.SharedKeys.v11567, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove156), (EN.Certificate.SharedKeys.v11874, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove138), (EN.Certificate.SharedKeys.v15179, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove148), (EN.Certificate.SharedKeys.v15588, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove139), (EN.Certificate.SharedKeys.v15236, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove234), (EN.Certificate.SharedKeys.v15626, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove140), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove233), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove141)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-286111) 33554432, #[(⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08506, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v17724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove157), (EN.Certificate.SharedKeys.v19298, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v19307, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove159), (EN.Certificate.SharedKeys.v20918, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v19312, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove161), (EN.Certificate.SharedKeys.v26388, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v26401, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove163), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v19315, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove165), (EN.Certificate.SharedKeys.v26389, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v26403, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove167), (EN.Certificate.SharedKeys.v30716, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v20923, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove169), (EN.Certificate.SharedKeys.v30724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v30731, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove171), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34704, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove173), (EN.Certificate.SharedKeys.v35093, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35102, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove175), (EN.Certificate.SharedKeys.v35831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v35120, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove177), (EN.Certificate.SharedKeys.v37457, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37469, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove179), (EN.Certificate.SharedKeys.v37770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v35122, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove181), (EN.Certificate.SharedKeys.v37458, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37470, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove183), (EN.Certificate.SharedKeys.v37771, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v35849, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove185), (EN.Certificate.SharedKeys.v37780, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37788, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove187), (EN.Certificate.SharedKeys.v37844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1005173) 67108864, #[(⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15295, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08505, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove126), (EN.Certificate.SharedKeys.v18890, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove189), (EN.Certificate.SharedKeys.v19298, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove158), (EN.Certificate.SharedKeys.v20861, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove190), (EN.Certificate.SharedKeys.v20918, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove160), (EN.Certificate.SharedKeys.v25925, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove191), (EN.Certificate.SharedKeys.v26388, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove162), (EN.Certificate.SharedKeys.v30590, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove192), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove164), (EN.Certificate.SharedKeys.v25926, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove193), (EN.Certificate.SharedKeys.v26389, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove166), (EN.Certificate.SharedKeys.v30592, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove194), (EN.Certificate.SharedKeys.v30716, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove168), (EN.Certificate.SharedKeys.v30600, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove195), (EN.Certificate.SharedKeys.v30724, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove170), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove196), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove172), (EN.Certificate.SharedKeys.v34966, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove197), (EN.Certificate.SharedKeys.v35093, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove174), (EN.Certificate.SharedKeys.v35731, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove198), (EN.Certificate.SharedKeys.v35831, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove176), (EN.Certificate.SharedKeys.v37402, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove199), (EN.Certificate.SharedKeys.v37457, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove178), (EN.Certificate.SharedKeys.v37705, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove200), (EN.Certificate.SharedKeys.v37770, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove180), (EN.Certificate.SharedKeys.v37403, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove201), (EN.Certificate.SharedKeys.v37458, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove182), (EN.Certificate.SharedKeys.v37706, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove202), (EN.Certificate.SharedKeys.v37771, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove184), (EN.Certificate.SharedKeys.v37715, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove203), (EN.Certificate.SharedKeys.v37780, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove186), (EN.Certificate.SharedKeys.v37824, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove204), (EN.Certificate.SharedKeys.v37844, EN.Certificate.ReplayDegreeMaskMoves.Rows09984.maskMove188)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10096
end
