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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14400
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P059
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P067
public import ENReplay.Keys.P069
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887
public import ENReplay.Keys.P008

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1512761) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03672, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v09463, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove1), (EN.Certificate.SharedKeys.v11644, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove2), (EN.Certificate.SharedKeys.v11675, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove3), (EN.Certificate.SharedKeys.v11913, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove4), (EN.Certificate.SharedKeys.v14263, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove5), (EN.Certificate.SharedKeys.v15296, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove6), (EN.Certificate.SharedKeys.v15339, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove7), (EN.Certificate.SharedKeys.v15710, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14312, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove9), (EN.Certificate.SharedKeys.v15310, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove10), (EN.Certificate.SharedKeys.v15348, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove11), (EN.Certificate.SharedKeys.v15718, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v15674, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15844, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove14), (EN.Certificate.SharedKeys.v15862, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove15), (EN.Certificate.SharedKeys.v15897, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-168483) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03669, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v12157, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove17), (EN.Certificate.SharedKeys.v14059, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove18), (EN.Certificate.SharedKeys.v14131, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove19), (EN.Certificate.SharedKeys.v15266, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove20), (EN.Certificate.SharedKeys.v14263, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove5), (EN.Certificate.SharedKeys.v15296, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove6), (EN.Certificate.SharedKeys.v15339, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove7), (EN.Certificate.SharedKeys.v15710, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14366, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove21), (EN.Certificate.SharedKeys.v15524, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15586, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove23), (EN.Certificate.SharedKeys.v15824, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove24), (EN.Certificate.SharedKeys.v15674, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15844, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove14), (EN.Certificate.SharedKeys.v15862, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove15), (EN.Certificate.SharedKeys.v15897, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-92507) 67108864, #[(⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12216, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v21606, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove26), (EN.Certificate.SharedKeys.v23405, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove27), (EN.Certificate.SharedKeys.v23408, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove28), (EN.Certificate.SharedKeys.v31131, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v23418, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove30), (EN.Certificate.SharedKeys.v31135, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v31140, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove32), (EN.Certificate.SharedKeys.v38001, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v23442, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove34), (EN.Certificate.SharedKeys.v31223, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v31231, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v38090, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v31242, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v38094, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v38102, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v43794, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove42), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v44024, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v44283, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v44289, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v44594, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44080, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove50), (EN.Certificate.SharedKeys.v44460, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44470, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44674, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove56), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (228225) 33554432, #[(⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12215, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v22622, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove58), (EN.Certificate.SharedKeys.v23405, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove27), (EN.Certificate.SharedKeys.v28960, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove59), (EN.Certificate.SharedKeys.v31131, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v28977, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove60), (EN.Certificate.SharedKeys.v31135, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v35866, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove61), (EN.Certificate.SharedKeys.v38001, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v30804, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove62), (EN.Certificate.SharedKeys.v31223, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v37953, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38090, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v37959, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove64), (EN.Certificate.SharedKeys.v38094, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v43694, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove66), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v41495, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44283, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v42898, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44594, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44388, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44460, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44630, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44674, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (369509) 67108864, #[(⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12214, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v22628, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove74), (EN.Certificate.SharedKeys.v23408, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove28), (EN.Certificate.SharedKeys.v28960, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove59), (EN.Certificate.SharedKeys.v31131, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v28984, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove75), (EN.Certificate.SharedKeys.v31140, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove32), (EN.Certificate.SharedKeys.v35866, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove61), (EN.Certificate.SharedKeys.v38001, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v30812, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove76), (EN.Certificate.SharedKeys.v31231, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v37953, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38090, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v37970, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove77), (EN.Certificate.SharedKeys.v38102, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43694, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v38619, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove78), (EN.Certificate.SharedKeys.v44024, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v41495, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44283, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v41509, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove79), (EN.Certificate.SharedKeys.v44289, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v42898, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44594, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove81), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove56), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-624193) 67108864, #[(⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12213, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v22651, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove82), (EN.Certificate.SharedKeys.v23418, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove30), (EN.Certificate.SharedKeys.v28977, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove60), (EN.Certificate.SharedKeys.v31135, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v28984, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove75), (EN.Certificate.SharedKeys.v31140, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove32), (EN.Certificate.SharedKeys.v35866, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove61), (EN.Certificate.SharedKeys.v38001, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v30823, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove83), (EN.Certificate.SharedKeys.v31242, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v37959, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove64), (EN.Certificate.SharedKeys.v38094, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v37970, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove77), (EN.Certificate.SharedKeys.v38102, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43694, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove84), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v41509, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove79), (EN.Certificate.SharedKeys.v44289, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v42898, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44594, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44398, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44470, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44630, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44674, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove81), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove56), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (194259) 33554432, #[(⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12212, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v23175, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove86), (EN.Certificate.SharedKeys.v23442, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove34), (EN.Certificate.SharedKeys.v30804, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove62), (EN.Certificate.SharedKeys.v31223, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v30812, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove76), (EN.Certificate.SharedKeys.v31231, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v37953, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38090, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v30823, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove83), (EN.Certificate.SharedKeys.v31242, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v37959, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove64), (EN.Certificate.SharedKeys.v38094, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v37970, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove77), (EN.Certificate.SharedKeys.v38102, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43694, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v44040, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove87), (EN.Certificate.SharedKeys.v44080, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove50), (EN.Certificate.SharedKeys.v44388, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44460, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44398, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44470, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44630, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44674, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove81), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove56), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-620163) 67108864, #[(⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12211, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v37864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove88), (EN.Certificate.SharedKeys.v43794, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove42), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove66), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v38619, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove78), (EN.Certificate.SharedKeys.v44024, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v41495, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44283, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v38654, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove84), (EN.Certificate.SharedKeys.v44030, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v41503, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44286, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v41509, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove79), (EN.Certificate.SharedKeys.v44289, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v42898, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44594, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44040, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove87), (EN.Certificate.SharedKeys.v44080, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove50), (EN.Certificate.SharedKeys.v44388, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44460, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44393, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44465, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44627, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44671, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44398, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44470, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44630, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44674, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove81), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove56), (EN.Certificate.SharedKeys.v44713, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44759, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-838929) 33554432, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5879, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03688, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v12222, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove89), (EN.Certificate.SharedKeys.v14169, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove90), (EN.Certificate.SharedKeys.v14169, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove91), (EN.Certificate.SharedKeys.v15285, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove92), (EN.Certificate.SharedKeys.v14200, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove9), (EN.Certificate.SharedKeys.v15334, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove10), (EN.Certificate.SharedKeys.v15334, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove11), (EN.Certificate.SharedKeys.v15730, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v14372, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove93), (EN.Certificate.SharedKeys.v15593, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15593, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove23), (EN.Certificate.SharedKeys.v15829, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove94), (EN.Certificate.SharedKeys.v15562, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15858, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove14), (EN.Certificate.SharedKeys.v15858, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove15), (EN.Certificate.SharedKeys.v15906, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (127543) 33554432, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03697, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove95), (EN.Certificate.SharedKeys.v09397, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove96), (EN.Certificate.SharedKeys.v11632, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove97), (EN.Certificate.SharedKeys.v11662, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove2), (EN.Certificate.SharedKeys.v11919, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove4), (EN.Certificate.SharedKeys.v14138, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove18), (EN.Certificate.SharedKeys.v15279, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove98), (EN.Certificate.SharedKeys.v15321, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove6), (EN.Certificate.SharedKeys.v15723, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14169, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove90), (EN.Certificate.SharedKeys.v15285, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove92), (EN.Certificate.SharedKeys.v15334, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove10), (EN.Certificate.SharedKeys.v15730, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v15593, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15829, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove94), (EN.Certificate.SharedKeys.v15858, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove14), (EN.Certificate.SharedKeys.v15906, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (127543) 33554432, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-195467) 33554432, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4095, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03693, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v09421, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove1), (EN.Certificate.SharedKeys.v11662, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove2), (EN.Certificate.SharedKeys.v11662, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove3), (EN.Certificate.SharedKeys.v11919, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove4), (EN.Certificate.SharedKeys.v14091, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove5), (EN.Certificate.SharedKeys.v15321, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove6), (EN.Certificate.SharedKeys.v15321, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove7), (EN.Certificate.SharedKeys.v15723, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14200, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove9), (EN.Certificate.SharedKeys.v15334, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove10), (EN.Certificate.SharedKeys.v15334, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove11), (EN.Certificate.SharedKeys.v15730, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v15562, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15858, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove14), (EN.Certificate.SharedKeys.v15858, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove15), (EN.Certificate.SharedKeys.v15906, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-403853) 67108864, #[(⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03690, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v12170, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove99), (EN.Certificate.SharedKeys.v14138, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove18), (EN.Certificate.SharedKeys.v14138, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove19), (EN.Certificate.SharedKeys.v15279, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove98), (EN.Certificate.SharedKeys.v14091, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove5), (EN.Certificate.SharedKeys.v15321, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove6), (EN.Certificate.SharedKeys.v15321, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove7), (EN.Certificate.SharedKeys.v15723, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14372, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove93), (EN.Certificate.SharedKeys.v15593, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15593, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove23), (EN.Certificate.SharedKeys.v15829, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove94), (EN.Certificate.SharedKeys.v15562, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15858, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove14), (EN.Certificate.SharedKeys.v15858, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove15), (EN.Certificate.SharedKeys.v15906, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (42235) 67108864, #[(⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12222, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v21607, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove26), (EN.Certificate.SharedKeys.v23409, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove27), (EN.Certificate.SharedKeys.v23409, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove28), (EN.Certificate.SharedKeys.v31133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v23412, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove30), (EN.Certificate.SharedKeys.v31138, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v31138, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove32), (EN.Certificate.SharedKeys.v38003, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v23443, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove100), (EN.Certificate.SharedKeys.v31232, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v31232, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v38092, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v31227, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v38096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove101), (EN.Certificate.SharedKeys.v38096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove102), (EN.Certificate.SharedKeys.v43717, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v43795, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove42), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v44027, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v44595, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44081, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove103), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44672, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44676, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove104), (EN.Certificate.SharedKeys.v44676, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove105), (EN.Certificate.SharedKeys.v44760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (45351) 33554432, #[(⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12221, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove106), (EN.Certificate.SharedKeys.v22629, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove58), (EN.Certificate.SharedKeys.v23409, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove27), (EN.Certificate.SharedKeys.v28964, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove59), (EN.Certificate.SharedKeys.v31133, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v28980, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove60), (EN.Certificate.SharedKeys.v31138, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v35868, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove61), (EN.Certificate.SharedKeys.v38003, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v30813, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove62), (EN.Certificate.SharedKeys.v31232, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v37956, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38092, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v37962, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove107), (EN.Certificate.SharedKeys.v38096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove101), (EN.Certificate.SharedKeys.v43695, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43717, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove66), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v41497, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v42900, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44595, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44628, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44672, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44632, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove108), (EN.Certificate.SharedKeys.v44676, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove104), (EN.Certificate.SharedKeys.v44714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (45351) 33554432, #[(⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (856987) 67108864, #[(⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12220, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v22634, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove82), (EN.Certificate.SharedKeys.v23412, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove30), (EN.Certificate.SharedKeys.v28980, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove60), (EN.Certificate.SharedKeys.v31138, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v28980, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove75), (EN.Certificate.SharedKeys.v31138, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove32), (EN.Certificate.SharedKeys.v35868, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove61), (EN.Certificate.SharedKeys.v38003, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v30808, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove83), (EN.Certificate.SharedKeys.v31227, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v37962, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove107), (EN.Certificate.SharedKeys.v38096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove101), (EN.Certificate.SharedKeys.v37962, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove109), (EN.Certificate.SharedKeys.v38096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove102), (EN.Certificate.SharedKeys.v43695, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43717, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v38634, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove84), (EN.Certificate.SharedKeys.v44027, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove79), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v42900, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44595, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44390, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44632, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove108), (EN.Certificate.SharedKeys.v44676, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove104), (EN.Certificate.SharedKeys.v44632, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove110), (EN.Certificate.SharedKeys.v44676, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove105), (EN.Certificate.SharedKeys.v44714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (70081) 8388608, #[(⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12219, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v23176, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove111), (EN.Certificate.SharedKeys.v23443, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove100), (EN.Certificate.SharedKeys.v30813, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove62), (EN.Certificate.SharedKeys.v31232, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v30813, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove76), (EN.Certificate.SharedKeys.v31232, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v37956, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38092, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v30808, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove83), (EN.Certificate.SharedKeys.v31227, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v37962, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove107), (EN.Certificate.SharedKeys.v38096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove101), (EN.Certificate.SharedKeys.v37962, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove109), (EN.Certificate.SharedKeys.v38096, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove102), (EN.Certificate.SharedKeys.v43695, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43717, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v44041, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove112), (EN.Certificate.SharedKeys.v44081, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove103), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44628, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44672, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44390, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44632, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove108), (EN.Certificate.SharedKeys.v44676, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove104), (EN.Certificate.SharedKeys.v44632, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove110), (EN.Certificate.SharedKeys.v44676, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove105), (EN.Certificate.SharedKeys.v44714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-589399) 33554432, #[(⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12218, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v37866, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove88), (EN.Certificate.SharedKeys.v43795, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove42), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove66), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove78), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v41497, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44284, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v38634, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove84), (EN.Certificate.SharedKeys.v44027, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v41507, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove79), (EN.Certificate.SharedKeys.v44288, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v42900, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44595, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44041, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove112), (EN.Certificate.SharedKeys.v44081, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove103), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44394, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44466, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44628, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44672, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44390, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44462, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44632, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove108), (EN.Certificate.SharedKeys.v44676, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove104), (EN.Certificate.SharedKeys.v44632, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove110), (EN.Certificate.SharedKeys.v44676, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove105), (EN.Certificate.SharedKeys.v44714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44760, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1902651) 67108864, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5879, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03704, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v12228, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove89), (EN.Certificate.SharedKeys.v14175, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove90), (EN.Certificate.SharedKeys.v14319, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove91), (EN.Certificate.SharedKeys.v15363, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove113), (EN.Certificate.SharedKeys.v14319, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove9), (EN.Certificate.SharedKeys.v15363, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove114), (EN.Certificate.SharedKeys.v15415, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove11), (EN.Certificate.SharedKeys.v15781, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v14331, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove21), (EN.Certificate.SharedKeys.v15512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15636, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove23), (EN.Certificate.SharedKeys.v15834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove24), (EN.Certificate.SharedKeys.v15636, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove115), (EN.Certificate.SharedKeys.v15876, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove15), (EN.Certificate.SharedKeys.v15912, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-863405) 67108864, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03714, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v09404, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove96), (EN.Certificate.SharedKeys.v11682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove97), (EN.Certificate.SharedKeys.v11682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove2), (EN.Certificate.SharedKeys.v11924, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove4), (EN.Certificate.SharedKeys.v14053, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove18), (EN.Certificate.SharedKeys.v15290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove20), (EN.Certificate.SharedKeys.v15290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove116), (EN.Certificate.SharedKeys.v15739, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14175, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove90), (EN.Certificate.SharedKeys.v15363, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove113), (EN.Certificate.SharedKeys.v15363, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove114), (EN.Certificate.SharedKeys.v15781, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v15512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove24), (EN.Certificate.SharedKeys.v15834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove115), (EN.Certificate.SharedKeys.v15912, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-119443) 8388608, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03709, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove117), (EN.Certificate.SharedKeys.v09470, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove118), (EN.Certificate.SharedKeys.v11682, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove97), (EN.Certificate.SharedKeys.v11752, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove3), (EN.Certificate.SharedKeys.v11924, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove4), (EN.Certificate.SharedKeys.v14243, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove19), (EN.Certificate.SharedKeys.v15290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove20), (EN.Certificate.SharedKeys.v15403, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove7), (EN.Certificate.SharedKeys.v15739, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14319, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove91), (EN.Certificate.SharedKeys.v15363, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove113), (EN.Certificate.SharedKeys.v15415, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove11), (EN.Certificate.SharedKeys.v15781, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v15636, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove23), (EN.Certificate.SharedKeys.v15834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove24), (EN.Certificate.SharedKeys.v15876, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove15), (EN.Certificate.SharedKeys.v15912, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-119443) 8388608, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1923701) 67108864, #[(⟨5, 511, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03706, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v12139, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove17), (EN.Certificate.SharedKeys.v14053, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove18), (EN.Certificate.SharedKeys.v14243, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove19), (EN.Certificate.SharedKeys.v15290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove20), (EN.Certificate.SharedKeys.v14243, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove5), (EN.Certificate.SharedKeys.v15290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove116), (EN.Certificate.SharedKeys.v15403, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove7), (EN.Certificate.SharedKeys.v15739, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14331, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove21), (EN.Certificate.SharedKeys.v15512, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15636, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove23), (EN.Certificate.SharedKeys.v15834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove24), (EN.Certificate.SharedKeys.v15636, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15834, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove115), (EN.Certificate.SharedKeys.v15876, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove15), (EN.Certificate.SharedKeys.v15912, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3683837) 67108864, #[(⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12228, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v21608, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove26), (EN.Certificate.SharedKeys.v23410, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove27), (EN.Certificate.SharedKeys.v23419, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove28), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v23419, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove30), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v31149, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove32), (EN.Certificate.SharedKeys.v38008, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v23439, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove34), (EN.Certificate.SharedKeys.v31222, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v31239, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v38093, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v31239, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v38093, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v38104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43718, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v43796, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove42), (EN.Certificate.SharedKeys.v44026, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v44596, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44078, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove50), (EN.Certificate.SharedKeys.v44459, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44678, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove119), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-154597) 16777216, #[(⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12227, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v22630, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove58), (EN.Certificate.SharedKeys.v23410, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove27), (EN.Certificate.SharedKeys.v28985, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove59), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v28985, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove60), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v35875, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove61), (EN.Certificate.SharedKeys.v38008, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v30803, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove62), (EN.Certificate.SharedKeys.v31222, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v37958, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38093, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v37958, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove64), (EN.Certificate.SharedKeys.v38093, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v43697, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43718, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v38630, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove66), (EN.Certificate.SharedKeys.v44026, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v41530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v41530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v42910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44596, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44387, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44459, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-151625) 16777216, #[(⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12226, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove120), (EN.Certificate.SharedKeys.v22652, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove74), (EN.Certificate.SharedKeys.v23419, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove28), (EN.Certificate.SharedKeys.v28985, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove59), (EN.Certificate.SharedKeys.v31141, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v29002, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove75), (EN.Certificate.SharedKeys.v31149, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove32), (EN.Certificate.SharedKeys.v35875, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove61), (EN.Certificate.SharedKeys.v38008, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v30820, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove76), (EN.Certificate.SharedKeys.v31239, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v37958, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38093, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v37976, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove77), (EN.Certificate.SharedKeys.v38104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43697, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43718, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove78), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v41530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v41540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove79), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v42910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44596, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44396, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44634, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove121), (EN.Certificate.SharedKeys.v44678, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove119), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-151625) 16777216, #[(⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2644193) 67108864, #[(⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12225, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v23169, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove86), (EN.Certificate.SharedKeys.v23439, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove34), (EN.Certificate.SharedKeys.v30803, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove62), (EN.Certificate.SharedKeys.v31222, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v30820, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove76), (EN.Certificate.SharedKeys.v31239, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v37958, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38093, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v30820, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove83), (EN.Certificate.SharedKeys.v31239, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v37958, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove64), (EN.Certificate.SharedKeys.v38093, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v37976, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove77), (EN.Certificate.SharedKeys.v38104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43697, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43718, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v44033, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove87), (EN.Certificate.SharedKeys.v44078, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove50), (EN.Certificate.SharedKeys.v44387, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44459, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44396, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44396, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44634, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove121), (EN.Certificate.SharedKeys.v44678, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove119), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-278515) 16777216, #[(⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12224, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v37871, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove88), (EN.Certificate.SharedKeys.v43796, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove42), (EN.Certificate.SharedKeys.v38630, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove66), (EN.Certificate.SharedKeys.v44026, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove78), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v41530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove84), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v41530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44290, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v41540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove79), (EN.Certificate.SharedKeys.v44293, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v42910, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44596, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44033, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove87), (EN.Certificate.SharedKeys.v44078, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove50), (EN.Certificate.SharedKeys.v44387, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44459, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44396, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44396, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44468, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44629, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44673, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44634, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove121), (EN.Certificate.SharedKeys.v44678, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove119), (EN.Certificate.SharedKeys.v44715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44761, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1355527) 67108864, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5879, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 15871, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03732, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v12234, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove89), (EN.Certificate.SharedKeys.v14207, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove90), (EN.Certificate.SharedKeys.v14207, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove91), (EN.Certificate.SharedKeys.v15375, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove113), (EN.Certificate.SharedKeys.v14325, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove9), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove114), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove122), (EN.Certificate.SharedKeys.v15786, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v14337, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove21), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove23), (EN.Certificate.SharedKeys.v15850, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove24), (EN.Certificate.SharedKeys.v15642, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove115), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove123), (EN.Certificate.SharedKeys.v15921, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-55241) 16777216, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove95), (EN.Certificate.SharedKeys.v09427, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove96), (EN.Certificate.SharedKeys.v11702, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove97), (EN.Certificate.SharedKeys.v11720, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove2), (EN.Certificate.SharedKeys.v11934, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove4), (EN.Certificate.SharedKeys.v14078, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove18), (EN.Certificate.SharedKeys.v15316, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove20), (EN.Certificate.SharedKeys.v15340, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove116), (EN.Certificate.SharedKeys.v15756, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14207, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove90), (EN.Certificate.SharedKeys.v15375, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove113), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove114), (EN.Certificate.SharedKeys.v15786, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15850, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove24), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove115), (EN.Certificate.SharedKeys.v15921, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-55241) 16777216, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove95), (EN.Certificate.SharedKeys.v09427, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove96), (EN.Certificate.SharedKeys.v11702, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove97), (EN.Certificate.SharedKeys.v11720, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove2), (EN.Certificate.SharedKeys.v11934, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove4), (EN.Certificate.SharedKeys.v14078, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove18), (EN.Certificate.SharedKeys.v15316, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove20), (EN.Certificate.SharedKeys.v15340, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove116), (EN.Certificate.SharedKeys.v15756, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14207, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove90), (EN.Certificate.SharedKeys.v15375, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove113), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove114), (EN.Certificate.SharedKeys.v15786, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15850, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove24), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove115), (EN.Certificate.SharedKeys.v15921, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-56923) 2097152, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8191, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03737, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v09483, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove1), (EN.Certificate.SharedKeys.v11720, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove2), (EN.Certificate.SharedKeys.v11720, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove3), (EN.Certificate.SharedKeys.v11934, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove4), (EN.Certificate.SharedKeys.v14250, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove5), (EN.Certificate.SharedKeys.v15340, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove116), (EN.Certificate.SharedKeys.v15340, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove124), (EN.Certificate.SharedKeys.v15756, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14325, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove9), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove114), (EN.Certificate.SharedKeys.v15399, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove122), (EN.Certificate.SharedKeys.v15786, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove12), (EN.Certificate.SharedKeys.v15642, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove115), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove123), (EN.Certificate.SharedKeys.v15921, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-210637) 16777216, #[(⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03734, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove0), (EN.Certificate.SharedKeys.v12145, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove17), (EN.Certificate.SharedKeys.v14078, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove18), (EN.Certificate.SharedKeys.v14078, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove19), (EN.Certificate.SharedKeys.v15316, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove20), (EN.Certificate.SharedKeys.v14250, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove5), (EN.Certificate.SharedKeys.v15340, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove116), (EN.Certificate.SharedKeys.v15340, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove124), (EN.Certificate.SharedKeys.v15756, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove8), (EN.Certificate.SharedKeys.v14337, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove21), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove22), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove23), (EN.Certificate.SharedKeys.v15850, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove24), (EN.Certificate.SharedKeys.v15642, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove13), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove115), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove123), (EN.Certificate.SharedKeys.v15921, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-152279) 16777216, #[(⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12234, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v21609, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove26), (EN.Certificate.SharedKeys.v23413, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove27), (EN.Certificate.SharedKeys.v23413, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove28), (EN.Certificate.SharedKeys.v31143, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v23420, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove30), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove32), (EN.Certificate.SharedKeys.v38009, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v23440, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove34), (EN.Certificate.SharedKeys.v31225, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v31225, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v38095, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v31240, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43719, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v43797, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove42), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v44291, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v44032, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v44597, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44079, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove50), (EN.Certificate.SharedKeys.v44461, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44461, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44675, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44469, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove119), (EN.Certificate.SharedKeys.v44762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2625) 8388608, #[(⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12233, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove106), (EN.Certificate.SharedKeys.v22635, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove58), (EN.Certificate.SharedKeys.v23413, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove27), (EN.Certificate.SharedKeys.v28987, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove59), (EN.Certificate.SharedKeys.v31143, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove29), (EN.Certificate.SharedKeys.v28991, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove60), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v35877, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove61), (EN.Certificate.SharedKeys.v38009, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v30806, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove62), (EN.Certificate.SharedKeys.v31225, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v37961, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38095, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v37964, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove64), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v43699, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43719, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v38636, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove66), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v41531, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44291, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v41533, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v42911, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44597, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44389, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44461, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44631, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44675, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44716, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (2625) 8388608, #[(⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1018833) 67108864, #[(⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12232, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v22653, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove82), (EN.Certificate.SharedKeys.v23420, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove30), (EN.Certificate.SharedKeys.v28991, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove60), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove31), (EN.Certificate.SharedKeys.v28991, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove75), (EN.Certificate.SharedKeys.v31145, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove32), (EN.Certificate.SharedKeys.v35877, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove61), (EN.Certificate.SharedKeys.v38009, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove33), (EN.Certificate.SharedKeys.v30821, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove83), (EN.Certificate.SharedKeys.v31240, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v37964, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove64), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v37964, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove77), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43699, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43719, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v38660, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove84), (EN.Certificate.SharedKeys.v44032, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v41533, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v41533, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove79), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v42911, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44597, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44397, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44469, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove121), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove119), (EN.Certificate.SharedKeys.v44716, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (6461) 16777216, #[(⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39918, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113643, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375783, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12231, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v23170, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove86), (EN.Certificate.SharedKeys.v23440, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove34), (EN.Certificate.SharedKeys.v30806, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove62), (EN.Certificate.SharedKeys.v31225, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove35), (EN.Certificate.SharedKeys.v30806, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove76), (EN.Certificate.SharedKeys.v31225, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove36), (EN.Certificate.SharedKeys.v37961, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove63), (EN.Certificate.SharedKeys.v38095, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove37), (EN.Certificate.SharedKeys.v30821, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove83), (EN.Certificate.SharedKeys.v31240, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove38), (EN.Certificate.SharedKeys.v37964, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove64), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove39), (EN.Certificate.SharedKeys.v37964, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove77), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove40), (EN.Certificate.SharedKeys.v43699, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove65), (EN.Certificate.SharedKeys.v43719, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove41), (EN.Certificate.SharedKeys.v44034, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove87), (EN.Certificate.SharedKeys.v44079, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove50), (EN.Certificate.SharedKeys.v44389, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44461, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44389, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44461, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44631, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44675, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44397, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44469, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove121), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove119), (EN.Certificate.SharedKeys.v44716, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-671091) 16777216, #[(⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113640, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375855, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120699, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376047, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120699, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376047, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128891, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376303, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376059, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376310, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376058, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376310, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12230, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove25), (EN.Certificate.SharedKeys.v37872, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove88), (EN.Certificate.SharedKeys.v43797, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove42), (EN.Certificate.SharedKeys.v38636, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove66), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove43), (EN.Certificate.SharedKeys.v38636, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove78), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove44), (EN.Certificate.SharedKeys.v41531, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove67), (EN.Certificate.SharedKeys.v44291, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove45), (EN.Certificate.SharedKeys.v38660, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove84), (EN.Certificate.SharedKeys.v44032, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove46), (EN.Certificate.SharedKeys.v41533, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove68), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove47), (EN.Certificate.SharedKeys.v41533, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove79), (EN.Certificate.SharedKeys.v44292, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove48), (EN.Certificate.SharedKeys.v42911, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove69), (EN.Certificate.SharedKeys.v44597, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove49), (EN.Certificate.SharedKeys.v44034, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove87), (EN.Certificate.SharedKeys.v44079, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove50), (EN.Certificate.SharedKeys.v44389, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove70), (EN.Certificate.SharedKeys.v44461, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove51), (EN.Certificate.SharedKeys.v44389, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove80), (EN.Certificate.SharedKeys.v44461, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove52), (EN.Certificate.SharedKeys.v44631, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove71), (EN.Certificate.SharedKeys.v44675, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove53), (EN.Certificate.SharedKeys.v44397, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove85), (EN.Certificate.SharedKeys.v44469, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove54), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove72), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove55), (EN.Certificate.SharedKeys.v44633, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove121), (EN.Certificate.SharedKeys.v44677, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove119), (EN.Certificate.SharedKeys.v44716, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove73), (EN.Certificate.SharedKeys.v44762, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove57)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-392745) 8388608, #[(⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03765, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12239, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove126), (EN.Certificate.SharedKeys.v14402, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14424, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove128), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14424, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14424, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove134), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15915, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15931, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-968675) 67108864, #[(⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -3), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03766, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12238, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v14402, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14422, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14422, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14422, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15913, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15931, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-921693) 67108864, #[(⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove150), (EN.Certificate.SharedKeys.v12274, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove151), (EN.Certificate.SharedKeys.v14422, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v14424, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove128), (EN.Certificate.SharedKeys.v15703, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14484, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove152), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14484, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove153), (EN.Certificate.SharedKeys.v15741, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15890, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15796, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15913, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15915, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15931, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-921693) 67108864, #[(⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def row13 : WeightedRow := ⟨mkRat (-921693) 67108864, #[(⟨5, 1023, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1559217) 33554432, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12239, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v21610, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (EN.Certificate.SharedKeys.v23448, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v23455, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v23455, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v23455, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43720, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v43803, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44538, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44538, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44538, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44736, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44781, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (939549) 67108864, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12238, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v23182, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove187), (EN.Certificate.SharedKeys.v23448, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v30827, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30827, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30827, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v43703, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43720, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44084, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44679, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44679, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44679, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44763, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44781, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows14432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-55893) 67108864, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12237, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove203), (EN.Certificate.SharedKeys.v23186, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove204), (EN.Certificate.SharedKeys.v23455, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v30827, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31246, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30837, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30837, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove206), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v37979, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38106, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37989, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43703, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43720, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove208), (EN.Certificate.SharedKeys.v44121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44483, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44538, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44679, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44483, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44538, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44679, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44690, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44736, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44763, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44781, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-55893) 67108864, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-55893) 67108864, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2284125) 67108864, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12236, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v43651, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (EN.Certificate.SharedKeys.v43803, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44084, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (EN.Certificate.SharedKeys.v44114, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove208), (EN.Certificate.SharedKeys.v44121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (EN.Certificate.SharedKeys.v44121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44483, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44538, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44679, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44089, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (EN.Certificate.SharedKeys.v44121, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44472, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44527, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44483, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44538, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44679, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44483, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44538, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44679, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44725, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44690, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44736, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44763, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44781, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1423191) 67108864, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03778, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (EN.Certificate.SharedKeys.v12244, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v14408, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14408, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (EN.Certificate.SharedKeys.v15708, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14430, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15895, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14430, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (EN.Certificate.SharedKeys.v15895, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15748, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15935, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-363039) 33554432, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03777, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove216), (EN.Certificate.SharedKeys.v12254, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove126), (EN.Certificate.SharedKeys.v14408, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (EN.Certificate.SharedKeys.v14440, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove128), (EN.Certificate.SharedKeys.v15708, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (EN.Certificate.SharedKeys.v14457, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15895, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14457, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove134), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (EN.Certificate.SharedKeys.v15895, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (EN.Certificate.SharedKeys.v15776, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15922, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15935, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-363039) 33554432, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-760669) 33554432, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03776, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove217), (EN.Certificate.SharedKeys.v12280, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove218), (EN.Certificate.SharedKeys.v14430, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (EN.Certificate.SharedKeys.v14457, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (EN.Certificate.SharedKeys.v14457, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove152), (EN.Certificate.SharedKeys.v15715, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (EN.Certificate.SharedKeys.v15758, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (EN.Certificate.SharedKeys.v15895, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (EN.Certificate.SharedKeys.v14489, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove219), (EN.Certificate.SharedKeys.v15748, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (EN.Certificate.SharedKeys.v15776, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (EN.Certificate.SharedKeys.v15776, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (EN.Certificate.SharedKeys.v15901, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (EN.Certificate.SharedKeys.v15922, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (EN.Certificate.SharedKeys.v15935, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-760669) 33554432, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (300801) 67108864, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12244, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v21611, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (EN.Certificate.SharedKeys.v23449, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v23449, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v31247, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v23456, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v38107, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v23456, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38107, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v31258, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43721, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v43804, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44528, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44539, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44782, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (245147) 33554432, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12243, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove220), (EN.Certificate.SharedKeys.v23183, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove187), (EN.Certificate.SharedKeys.v23449, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v30828, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (EN.Certificate.SharedKeys.v31247, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v30829, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38107, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30829, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (EN.Certificate.SharedKeys.v38107, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v37981, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v43704, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43721, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44085, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove221), (EN.Certificate.SharedKeys.v44115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44473, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44528, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44680, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44680, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44681, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44782, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (245147) 33554432, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (160747) 16777216, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12242, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove222), (EN.Certificate.SharedKeys.v23187, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove223), (EN.Certificate.SharedKeys.v23456, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v30829, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v30829, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (EN.Certificate.SharedKeys.v31248, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v37980, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (EN.Certificate.SharedKeys.v38107, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v30838, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove224), (EN.Certificate.SharedKeys.v31258, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v37981, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v37981, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (EN.Certificate.SharedKeys.v38108, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43704, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (EN.Certificate.SharedKeys.v43721, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v44090, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (EN.Certificate.SharedKeys.v44122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44680, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44484, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44539, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44681, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44681, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44782, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (160747) 16777216, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-655821) 16777216, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12241, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v43652, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (EN.Certificate.SharedKeys.v43804, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44085, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove221), (EN.Certificate.SharedKeys.v44115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44085, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove208), (EN.Certificate.SharedKeys.v44115, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44473, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (EN.Certificate.SharedKeys.v44528, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44090, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (EN.Certificate.SharedKeys.v44122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44680, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (EN.Certificate.SharedKeys.v44726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44090, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (EN.Certificate.SharedKeys.v44122, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44474, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (EN.Certificate.SharedKeys.v44529, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44680, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (EN.Certificate.SharedKeys.v44726, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44484, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (EN.Certificate.SharedKeys.v44539, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44681, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (EN.Certificate.SharedKeys.v44727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44681, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (EN.Certificate.SharedKeys.v44727, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44764, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (EN.Certificate.SharedKeys.v44782, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-94273) 16777216, #[(⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12249, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (EN.Certificate.SharedKeys.v21612, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (EN.Certificate.SharedKeys.v23451, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (EN.Certificate.SharedKeys.v23458, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (EN.Certificate.SharedKeys.v23458, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (EN.Certificate.SharedKeys.v31260, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (EN.Certificate.SharedKeys.v23458, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (EN.Certificate.SharedKeys.v31260, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (EN.Certificate.SharedKeys.v31260, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (EN.Certificate.SharedKeys.v38109, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (EN.Certificate.SharedKeys.v38116, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (EN.Certificate.SharedKeys.v43722, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (EN.Certificate.SharedKeys.v43799, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (EN.Certificate.SharedKeys.v44116, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (EN.Certificate.SharedKeys.v44123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (EN.Certificate.SharedKeys.v44123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (EN.Certificate.SharedKeys.v44540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (EN.Certificate.SharedKeys.v44123, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (EN.Certificate.SharedKeys.v44530, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (EN.Certificate.SharedKeys.v44540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (EN.Certificate.SharedKeys.v44540, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (EN.Certificate.SharedKeys.v44728, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (EN.Certificate.SharedKeys.v44737, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (EN.Certificate.SharedKeys.v44783, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14448
end
