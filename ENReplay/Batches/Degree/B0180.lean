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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11520
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1336839) 67108864, #[(⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5879, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03693, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v12220, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove1), (EN.Certificate.SharedKeys.v14167, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (EN.Certificate.SharedKeys.v14167, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove3), (EN.Certificate.SharedKeys.v15286, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove4), (EN.Certificate.SharedKeys.v14201, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove5), (EN.Certificate.SharedKeys.v15336, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove6), (EN.Certificate.SharedKeys.v15336, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove7), (EN.Certificate.SharedKeys.v15731, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v14371, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove9), (EN.Certificate.SharedKeys.v15591, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15591, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove11), (EN.Certificate.SharedKeys.v15830, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (EN.Certificate.SharedKeys.v15564, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove14), (EN.Certificate.SharedKeys.v15860, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove15), (EN.Certificate.SharedKeys.v15909, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-371205) 67108864, #[(⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09424, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v17905, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (EN.Certificate.SharedKeys.v19865, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v19865, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21078, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v23125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v27253, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v27253, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (EN.Certificate.SharedKeys.v31261, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v23143, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v27263, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v27263, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (EN.Certificate.SharedKeys.v31268, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v34850, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35430, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35430, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v36120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38688, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39741, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39741, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40296, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38695, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39751, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39751, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40304, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40527, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40795, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40795, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40887, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (6373) 8388608, #[(⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09423, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove50), (EN.Certificate.SharedKeys.v19364, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove51), (EN.Certificate.SharedKeys.v19865, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v21007, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21078, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26922, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27253, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v31111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31261, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26941, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27263, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v31118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31268, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v38078, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35230, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (EN.Certificate.SharedKeys.v35430, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35978, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39636, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39741, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v40220, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40296, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39646, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39751, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v40228, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40304, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40795, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40851, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40887, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (6373) 8388608, #[(⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (204595) 33554432, #[(⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09422, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v22618, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (EN.Certificate.SharedKeys.v23125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v26922, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27253, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v26922, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27253, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (EN.Certificate.SharedKeys.v31111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31261, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v30374, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38078, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38627, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38688, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39636, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39741, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39636, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39741, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40220, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40296, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v40481, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40527, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40795, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40795, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40851, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40887, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-101097) 67108864, #[(⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09421, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v22634, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove75), (EN.Certificate.SharedKeys.v23143, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v26941, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27263, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v26941, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (EN.Certificate.SharedKeys.v27263, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (EN.Certificate.SharedKeys.v31118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31268, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30374, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36995, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38078, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38634, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38695, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39646, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39751, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39646, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39751, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40228, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40304, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40481, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40527, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40795, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40795, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40851, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40887, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1245843) 67108864, #[(⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09420, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v34765, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (EN.Certificate.SharedKeys.v34850, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35230, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (EN.Certificate.SharedKeys.v35430, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35230, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove80), (EN.Certificate.SharedKeys.v35430, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35978, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38627, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38688, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39636, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39741, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39636, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39741, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40220, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40296, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38634, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38695, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39646, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39751, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39646, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39751, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40228, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40304, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40481, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40527, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40795, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40795, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40851, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40887, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-27129) 2097152, #[(⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03744, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09431, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove81), (EN.Certificate.SharedKeys.v11705, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (EN.Certificate.SharedKeys.v11724, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove83), (EN.Certificate.SharedKeys.v11937, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14082, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (EN.Certificate.SharedKeys.v15319, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v15344, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (EN.Certificate.SharedKeys.v15760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14208, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove3), (EN.Certificate.SharedKeys.v15376, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove89), (EN.Certificate.SharedKeys.v15401, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (EN.Certificate.SharedKeys.v15788, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove11), (EN.Certificate.SharedKeys.v15852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove91), (EN.Certificate.SharedKeys.v15924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-197997) 33554432, #[(⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03745, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09430, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v11705, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (EN.Certificate.SharedKeys.v11722, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (EN.Certificate.SharedKeys.v11937, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14080, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (EN.Certificate.SharedKeys.v15319, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v15341, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (EN.Certificate.SharedKeys.v15760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14206, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (EN.Certificate.SharedKeys.v15376, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove89), (EN.Certificate.SharedKeys.v15398, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (EN.Certificate.SharedKeys.v15788, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-392159) 33554432, #[(⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03743, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09485, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove97), (EN.Certificate.SharedKeys.v11722, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (EN.Certificate.SharedKeys.v11724, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove83), (EN.Certificate.SharedKeys.v11937, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14251, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (EN.Certificate.SharedKeys.v15341, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (EN.Certificate.SharedKeys.v15344, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (EN.Certificate.SharedKeys.v15760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14324, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove5), (EN.Certificate.SharedKeys.v15398, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (EN.Certificate.SharedKeys.v15401, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (EN.Certificate.SharedKeys.v15788, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove91), (EN.Certificate.SharedKeys.v15924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-633049) 67108864, #[(⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03742, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v12147, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove99), (EN.Certificate.SharedKeys.v14080, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (EN.Certificate.SharedKeys.v14082, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (EN.Certificate.SharedKeys.v15319, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v14251, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (EN.Certificate.SharedKeys.v15341, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (EN.Certificate.SharedKeys.v15344, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (EN.Certificate.SharedKeys.v15760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14336, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove11), (EN.Certificate.SharedKeys.v15852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove91), (EN.Certificate.SharedKeys.v15924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-802159) 67108864, #[(⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03741, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v12233, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove1), (EN.Certificate.SharedKeys.v14206, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (EN.Certificate.SharedKeys.v14208, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove3), (EN.Certificate.SharedKeys.v15376, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove89), (EN.Certificate.SharedKeys.v14324, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove5), (EN.Certificate.SharedKeys.v15398, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (EN.Certificate.SharedKeys.v15401, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (EN.Certificate.SharedKeys.v15788, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v14336, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove11), (EN.Certificate.SharedKeys.v15852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (EN.Certificate.SharedKeys.v15641, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15867, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove91), (EN.Certificate.SharedKeys.v15924, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-107331) 33554432, #[(⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09431, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v17906, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (EN.Certificate.SharedKeys.v19866, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v19869, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21079, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v23123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v27252, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v27256, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (EN.Certificate.SharedKeys.v31262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v23144, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v27264, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v27268, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (EN.Certificate.SharedKeys.v31270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36993, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v34851, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35432, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35434, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v36122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38689, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39742, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39744, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40297, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38697, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39753, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39755, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40306, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40528, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40796, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40798, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40888, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (327021) 67108864, #[(⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09430, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v19370, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove101), (EN.Certificate.SharedKeys.v19866, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v21008, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21079, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26921, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27252, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v31112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26942, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27264, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v31121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36993, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35241, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (EN.Certificate.SharedKeys.v35432, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35980, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39637, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39742, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v40221, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40297, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39648, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39753, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v40230, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40306, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40720, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40796, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40888, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-334713) 33554432, #[(⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09429, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v19373, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove103), (EN.Certificate.SharedKeys.v19869, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21008, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21079, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26925, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27256, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (EN.Certificate.SharedKeys.v31112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26946, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (EN.Certificate.SharedKeys.v27268, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (EN.Certificate.SharedKeys.v31121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35243, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (EN.Certificate.SharedKeys.v35434, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35980, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39639, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39744, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40221, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40297, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39650, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39755, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40230, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40306, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40722, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40798, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40888, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-8005) 16777216, #[(⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09428, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v22616, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (EN.Certificate.SharedKeys.v23123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v26921, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27252, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v26925, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27256, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (EN.Certificate.SharedKeys.v31112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v30370, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36993, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38628, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38689, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39637, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39742, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39639, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39744, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40221, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40297, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v40482, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40528, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40720, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40796, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40722, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40798, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40888, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (303289) 67108864, #[(⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09427, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v22635, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove75), (EN.Certificate.SharedKeys.v23144, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v26942, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27264, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v26946, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (EN.Certificate.SharedKeys.v27268, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (EN.Certificate.SharedKeys.v31121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30370, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36993, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36926, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36996, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38636, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38697, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39648, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39753, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39650, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39755, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40230, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40306, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40482, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40528, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40720, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40796, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40722, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40798, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40888, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (287519) 67108864, #[(⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09426, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v34766, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (EN.Certificate.SharedKeys.v34851, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35241, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (EN.Certificate.SharedKeys.v35432, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35243, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (EN.Certificate.SharedKeys.v35434, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35980, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38628, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38689, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39637, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39742, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39639, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39744, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40221, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40297, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38636, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38697, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39648, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39753, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39650, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39755, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40230, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40306, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40482, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40528, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40720, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40796, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40722, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40798, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40888, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1048723) 16777216, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03757, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09438, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove105), (EN.Certificate.SharedKeys.v11710, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (EN.Certificate.SharedKeys.v11731, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove106), (EN.Certificate.SharedKeys.v11942, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14189, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (EN.Certificate.SharedKeys.v15329, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v15387, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (EN.Certificate.SharedKeys.v15771, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove3), (EN.Certificate.SharedKeys.v15330, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove107), (EN.Certificate.SharedKeys.v15358, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (EN.Certificate.SharedKeys.v15772, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (EN.Certificate.SharedKeys.v15552, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove109), (EN.Certificate.SharedKeys.v15856, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (EN.Certificate.SharedKeys.v15874, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (EN.Certificate.SharedKeys.v15928, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-141225) 33554432, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03758, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09437, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v11710, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (EN.Certificate.SharedKeys.v11729, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (EN.Certificate.SharedKeys.v11942, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14099, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (EN.Certificate.SharedKeys.v15329, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v15355, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (EN.Certificate.SharedKeys.v15771, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14187, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (EN.Certificate.SharedKeys.v15330, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove107), (EN.Certificate.SharedKeys.v15384, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (EN.Certificate.SharedKeys.v15772, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (EN.Certificate.SharedKeys.v15549, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15856, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (EN.Certificate.SharedKeys.v15870, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15928, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-597989) 67108864, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09490, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove97), (EN.Certificate.SharedKeys.v11729, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (EN.Certificate.SharedKeys.v11731, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove106), (EN.Certificate.SharedKeys.v11942, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14278, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (EN.Certificate.SharedKeys.v15355, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (EN.Certificate.SharedKeys.v15387, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (EN.Certificate.SharedKeys.v15771, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14279, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove111), (EN.Certificate.SharedKeys.v15384, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (EN.Certificate.SharedKeys.v15358, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (EN.Certificate.SharedKeys.v15772, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (EN.Certificate.SharedKeys.v15660, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15870, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15874, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (EN.Certificate.SharedKeys.v15928, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-10073425) 67108864, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03754, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v12179, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove112), (EN.Certificate.SharedKeys.v14187, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (EN.Certificate.SharedKeys.v14101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove3), (EN.Certificate.SharedKeys.v15330, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove107), (EN.Certificate.SharedKeys.v14279, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove111), (EN.Certificate.SharedKeys.v15384, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove95), (EN.Certificate.SharedKeys.v15358, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove90), (EN.Certificate.SharedKeys.v15772, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove108), (EN.Certificate.SharedKeys.v14353, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (EN.Certificate.SharedKeys.v15549, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15552, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove109), (EN.Certificate.SharedKeys.v15856, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (EN.Certificate.SharedKeys.v15660, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15870, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15874, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (EN.Certificate.SharedKeys.v15928, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-503541) 67108864, #[(⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15871, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 16383, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03755, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v12178, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove99), (EN.Certificate.SharedKeys.v14099, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (EN.Certificate.SharedKeys.v14189, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (EN.Certificate.SharedKeys.v15329, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v14278, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (EN.Certificate.SharedKeys.v15355, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove94), (EN.Certificate.SharedKeys.v15387, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove87), (EN.Certificate.SharedKeys.v15771, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14353, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (EN.Certificate.SharedKeys.v15549, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15552, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove109), (EN.Certificate.SharedKeys.v15856, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove12), (EN.Certificate.SharedKeys.v15660, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15870, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15874, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove110), (EN.Certificate.SharedKeys.v15928, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-570435) 67108864, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09438, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v17907, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (EN.Certificate.SharedKeys.v19867, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v19870, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21080, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v23126, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v27254, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v27258, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (EN.Certificate.SharedKeys.v31264, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v23141, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v27262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v27266, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (EN.Certificate.SharedKeys.v31269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30717, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36994, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36997, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v34852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35433, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35435, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v36123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38690, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39743, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39745, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40298, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38696, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39752, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39754, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40305, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40529, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40797, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40799, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40889, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-182029) 8388608, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09437, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v19371, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove101), (EN.Certificate.SharedKeys.v19867, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v21009, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21080, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26923, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27254, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v31114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31264, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26940, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v31119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36923, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36994, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v38081, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35242, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (EN.Certificate.SharedKeys.v35433, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35981, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39638, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39743, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v40222, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40298, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39647, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39752, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v40229, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40305, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40721, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40797, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40853, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40889, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1215539) 67108864, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09436, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v19374, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove103), (EN.Certificate.SharedKeys.v19870, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21009, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21080, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26927, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27258, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (EN.Certificate.SharedKeys.v31114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31264, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26944, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (EN.Certificate.SharedKeys.v27266, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (EN.Certificate.SharedKeys.v31119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36928, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36997, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38081, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35244, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (EN.Certificate.SharedKeys.v35435, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35981, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39745, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40222, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40298, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39649, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39754, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40229, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40305, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40723, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40799, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40853, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40889, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-260365) 16777216, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09435, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v22619, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (EN.Certificate.SharedKeys.v23126, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v26923, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27254, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v26927, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27258, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove24), (EN.Certificate.SharedKeys.v31114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31264, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v30372, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30717, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36923, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36994, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36928, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36997, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38081, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38629, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38690, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39638, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39743, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39745, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40222, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40298, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v40483, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40529, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40721, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40797, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40723, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40799, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40853, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40889, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-123087) 33554432, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09434, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v22632, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove75), (EN.Certificate.SharedKeys.v23141, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v26940, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v26944, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (EN.Certificate.SharedKeys.v27266, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove28), (EN.Certificate.SharedKeys.v31119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30372, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30717, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36923, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36994, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36928, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36997, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38081, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38635, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38696, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39647, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39752, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39649, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39754, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40229, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40305, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40483, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40529, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40721, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40797, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40723, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40799, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40853, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40889, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1833) 8388608, #[(⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09433, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v34767, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (EN.Certificate.SharedKeys.v34852, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35242, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (EN.Certificate.SharedKeys.v35433, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35244, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (EN.Certificate.SharedKeys.v35435, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35981, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38629, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38690, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39638, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39743, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39745, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40222, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40298, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38635, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38696, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39647, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39752, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39649, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39754, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40229, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40305, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40483, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40529, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40721, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40797, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40723, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40799, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40853, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40889, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-214911) 8388608, #[(⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09443, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v17908, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (EN.Certificate.SharedKeys.v19877, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v19877, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21081, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v23151, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v27269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v27269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v23151, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v27269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove115), (EN.Certificate.SharedKeys.v27269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove116), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36998, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36998, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v34842, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35421, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35421, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v36112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38698, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40307, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38698, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40307, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40530, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40800, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40800, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40890, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-415905) 16777216, #[(⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09442, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove50), (EN.Certificate.SharedKeys.v19375, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove101), (EN.Certificate.SharedKeys.v19877, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v21011, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21081, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26947, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v31123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26947, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove115), (EN.Certificate.SharedKeys.v31123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36937, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36998, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35233, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (EN.Certificate.SharedKeys.v35421, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35970, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39651, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v40231, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40307, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39651, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v40231, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40307, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40724, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40800, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40854, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40890, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-415905) 16777216, #[(⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2598267) 67108864, #[(⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09441, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove117), (EN.Certificate.SharedKeys.v22636, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (EN.Certificate.SharedKeys.v23151, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v26947, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v26947, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27269, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31272, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v30382, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30733, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36937, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36998, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36937, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36998, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38084, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38637, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38698, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39651, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39651, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40231, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40307, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v40484, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40530, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40724, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40800, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40724, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40800, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40854, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40890, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2598267) 67108864, #[(⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2049353) 67108864, #[(⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114174, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09440, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v34758, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (EN.Certificate.SharedKeys.v34842, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35233, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (EN.Certificate.SharedKeys.v35421, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35233, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (EN.Certificate.SharedKeys.v35421, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35970, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38637, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38698, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39651, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39651, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40231, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40307, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38637, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38698, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39651, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39651, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39756, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40231, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40307, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40484, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40530, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40724, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40800, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40724, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40800, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40854, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40890, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-283947) 67108864, #[(⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114175, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09448, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v17910, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (EN.Certificate.SharedKeys.v19878, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v19878, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21082, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v23154, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31273, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v23154, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove115), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove116), (EN.Certificate.SharedKeys.v31273, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30736, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36999, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove118), (EN.Certificate.SharedKeys.v36999, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove119), (EN.Certificate.SharedKeys.v38121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v34845, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35423, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35423, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v36114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38701, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40311, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38701, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40311, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40533, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40804, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40804, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40892, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-425631) 67108864, #[(⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09447, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove50), (EN.Certificate.SharedKeys.v19365, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove51), (EN.Certificate.SharedKeys.v19878, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v21012, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21082, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26949, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v31124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31273, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26949, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove115), (EN.Certificate.SharedKeys.v31124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31273, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36939, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36999, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove118), (EN.Certificate.SharedKeys.v38085, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35229, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (EN.Certificate.SharedKeys.v35423, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35972, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39655, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v40235, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40311, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39655, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v40235, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40311, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40728, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40804, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40856, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40892, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-425631) 67108864, #[(⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-178669) 16777216, #[(⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09446, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove117), (EN.Certificate.SharedKeys.v22639, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (EN.Certificate.SharedKeys.v23154, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v26949, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v26949, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31273, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v30385, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30736, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36939, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36999, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove118), (EN.Certificate.SharedKeys.v36939, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v36999, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove119), (EN.Certificate.SharedKeys.v38085, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38701, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39655, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39655, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40235, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40311, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v40487, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40533, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40728, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40804, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40728, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40804, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40856, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40892, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-178669) 16777216, #[(⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-605895) 67108864, #[(⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114047, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114174, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09445, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v34760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (EN.Certificate.SharedKeys.v34845, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35229, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (EN.Certificate.SharedKeys.v35423, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35229, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove80), (EN.Certificate.SharedKeys.v35423, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35972, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38701, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39655, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39655, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40235, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40311, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38701, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39655, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39655, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39760, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40235, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40311, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40487, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40533, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40728, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40804, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40728, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40804, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40856, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40892, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-64439) 4194304, #[(⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09455, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v17911, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (EN.Certificate.SharedKeys.v19879, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v19881, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21083, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v23152, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v27272, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v23155, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v27271, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove116), (EN.Certificate.SharedKeys.v31275, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36999, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v37000, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v34846, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35425, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35426, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v36116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38702, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39761, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39763, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40312, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38703, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39762, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39764, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40313, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40534, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40805, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40806, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40893, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-660083) 33554432, #[(⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09454, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v19372, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove51), (EN.Certificate.SharedKeys.v19879, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v21013, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21083, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26948, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v31125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26950, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27271, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v31127, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31275, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36938, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36999, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35236, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (EN.Certificate.SharedKeys.v35425, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35974, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39656, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39761, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v40236, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40312, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39657, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39762, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v40237, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40313, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40729, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40805, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40857, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40893, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1010771) 33554432, #[(⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09453, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v19377, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove103), (EN.Certificate.SharedKeys.v19881, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21013, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21083, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26952, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27272, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26954, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove116), (EN.Certificate.SharedKeys.v31127, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31275, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36941, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v37000, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35237, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (EN.Certificate.SharedKeys.v35426, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35974, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39658, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39763, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40236, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40312, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39659, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39764, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40237, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40313, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40730, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40806, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40857, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40893, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1774721) 67108864, #[(⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09452, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v22637, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (EN.Certificate.SharedKeys.v23152, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v26948, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27270, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove23), (EN.Certificate.SharedKeys.v26952, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27272, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v30383, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36938, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36999, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36941, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v37000, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38641, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38702, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39656, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39761, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39658, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39763, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40236, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40312, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v40488, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40534, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40729, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40805, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40730, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40806, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40857, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40893, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1762731) 67108864, #[(⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09451, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v22640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove75), (EN.Certificate.SharedKeys.v23155, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v26950, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27271, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove27), (EN.Certificate.SharedKeys.v26954, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove76), (EN.Certificate.SharedKeys.v27273, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove116), (EN.Certificate.SharedKeys.v31127, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31275, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30383, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30734, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36938, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v36999, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v36941, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v37000, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove32), (EN.Certificate.SharedKeys.v38087, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38642, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38703, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39657, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39762, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39659, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39764, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40237, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40313, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40488, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40534, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40729, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40805, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40730, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40806, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40857, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40893, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1027065) 33554432, #[(⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (EN.Certificate.SharedKeys.v34846, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35236, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove102), (EN.Certificate.SharedKeys.v35425, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35237, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove104), (EN.Certificate.SharedKeys.v35426, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35974, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38641, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38702, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39656, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39761, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39658, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39763, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40236, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40312, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38642, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38703, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39657, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39762, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39659, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39764, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40237, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40313, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40488, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40534, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40729, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40805, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40730, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40806, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40857, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40893, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03645 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-280711) 33554432, #[(⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03647, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09460, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove97), (EN.Certificate.SharedKeys.v11640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (EN.Certificate.SharedKeys.v11640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove83), (EN.Certificate.SharedKeys.v11906, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14306, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove120), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove121), (EN.Certificate.SharedKeys.v15702, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14306, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove5), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove6), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove7), (EN.Certificate.SharedKeys.v15702, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v15698, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15836, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove14), (EN.Certificate.SharedKeys.v15836, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove15), (EN.Certificate.SharedKeys.v15889, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03645 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-422963) 67108864, #[(⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03650, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove123), (EN.Certificate.SharedKeys.v09361, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v11609, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (EN.Certificate.SharedKeys.v11640, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (EN.Certificate.SharedKeys.v11906, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (EN.Certificate.SharedKeys.v15262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove120), (EN.Certificate.SharedKeys.v15702, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (EN.Certificate.SharedKeys.v15262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove89), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove6), (EN.Certificate.SharedKeys.v15702, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v15567, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15820, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (EN.Certificate.SharedKeys.v15836, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove14), (EN.Certificate.SharedKeys.v15889, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-422963) 67108864, #[(⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03645 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-176185) 16777216, #[(⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03646, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove125), (EN.Certificate.SharedKeys.v12201, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove99), (EN.Certificate.SharedKeys.v14105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (EN.Certificate.SharedKeys.v14105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (EN.Certificate.SharedKeys.v15262, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v14306, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove120), (EN.Certificate.SharedKeys.v15293, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove121), (EN.Certificate.SharedKeys.v15702, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14391, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (EN.Certificate.SharedKeys.v15567, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15567, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove11), (EN.Certificate.SharedKeys.v15820, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (EN.Certificate.SharedKeys.v15698, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15836, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove14), (EN.Certificate.SharedKeys.v15836, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove15), (EN.Certificate.SharedKeys.v15889, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-176185) 16777216, #[(⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1157913) 67108864, #[(⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15359, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09460, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v17912, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (EN.Certificate.SharedKeys.v19882, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v19882, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21084, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v23165, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31277, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v23165, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove115), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove116), (EN.Certificate.SharedKeys.v31277, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30747, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v37001, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove118), (EN.Certificate.SharedKeys.v37001, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove119), (EN.Certificate.SharedKeys.v38123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v34854, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v36125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40332, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40332, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40544, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40825, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40825, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40894, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-93089) 8388608, #[(⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09459, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove50), (EN.Certificate.SharedKeys.v19360, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove51), (EN.Certificate.SharedKeys.v19882, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v21015, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove52), (EN.Certificate.SharedKeys.v21084, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v26962, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v31129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31277, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v26962, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove55), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove115), (EN.Certificate.SharedKeys.v31129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove56), (EN.Certificate.SharedKeys.v31277, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v36951, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v37001, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove118), (EN.Certificate.SharedKeys.v38089, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v35225, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35983, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v39681, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v40256, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40332, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v39681, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v40256, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40332, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40749, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40825, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40858, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40894, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-93089) 8388608, #[(⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15343, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-235155) 33554432, #[(⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09458, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove117), (EN.Certificate.SharedKeys.v22650, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove67), (EN.Certificate.SharedKeys.v23165, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v26962, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove53), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v26962, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove68), (EN.Certificate.SharedKeys.v27274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove54), (EN.Certificate.SharedKeys.v31277, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v30396, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove69), (EN.Certificate.SharedKeys.v30747, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v36951, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove57), (EN.Certificate.SharedKeys.v37001, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove118), (EN.Certificate.SharedKeys.v36951, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove70), (EN.Certificate.SharedKeys.v37001, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove119), (EN.Certificate.SharedKeys.v38089, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove58), (EN.Certificate.SharedKeys.v38123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39681, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39681, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40256, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40332, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v40498, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40544, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40749, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40825, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40749, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40825, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40858, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40894, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-235155) 33554432, #[(⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48119, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111615, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114494, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-829777) 67108864, #[(⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114046, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114047, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 114174, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114494, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09457, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v34769, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove79), (EN.Certificate.SharedKeys.v34854, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35225, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove59), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35225, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove80), (EN.Certificate.SharedKeys.v35437, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v35983, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove60), (EN.Certificate.SharedKeys.v36125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove71), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39681, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove61), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39681, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove72), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40256, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove62), (EN.Certificate.SharedKeys.v40332, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove77), (EN.Certificate.SharedKeys.v38713, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39681, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove63), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39681, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove78), (EN.Certificate.SharedKeys.v39786, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40256, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove64), (EN.Certificate.SharedKeys.v40332, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40498, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove73), (EN.Certificate.SharedKeys.v40544, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40749, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove65), (EN.Certificate.SharedKeys.v40825, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40749, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove74), (EN.Certificate.SharedKeys.v40825, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40858, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove66), (EN.Certificate.SharedKeys.v40894, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1693753) 67108864, #[(⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03674, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09467, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove97), (EN.Certificate.SharedKeys.v11647, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (EN.Certificate.SharedKeys.v11678, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove83), (EN.Certificate.SharedKeys.v11915, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14267, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (EN.Certificate.SharedKeys.v15298, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove120), (EN.Certificate.SharedKeys.v15343, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove121), (EN.Certificate.SharedKeys.v15713, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14313, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove5), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove6), (EN.Certificate.SharedKeys.v15350, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove7), (EN.Certificate.SharedKeys.v15719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v15676, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15846, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15866, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove15), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-86961) 4194304, #[(⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03683, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09373, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v11621, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (EN.Certificate.SharedKeys.v11647, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove92), (EN.Certificate.SharedKeys.v11915, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14060, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (EN.Certificate.SharedKeys.v15267, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v15298, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove120), (EN.Certificate.SharedKeys.v15713, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (EN.Certificate.SharedKeys.v15274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove89), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove6), (EN.Certificate.SharedKeys.v15719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v15522, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (EN.Certificate.SharedKeys.v15846, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-266669) 16777216, #[(⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03678, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v09392, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove81), (EN.Certificate.SharedKeys.v11621, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove82), (EN.Certificate.SharedKeys.v11678, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove83), (EN.Certificate.SharedKeys.v11915, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove84), (EN.Certificate.SharedKeys.v14132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (EN.Certificate.SharedKeys.v15267, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v15343, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove121), (EN.Certificate.SharedKeys.v15713, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14160, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove3), (EN.Certificate.SharedKeys.v15274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove89), (EN.Certificate.SharedKeys.v15350, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove7), (EN.Certificate.SharedKeys.v15719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove11), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (EN.Certificate.SharedKeys.v15866, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove15), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-283445) 16777216, #[(⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03673, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v12158, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove99), (EN.Certificate.SharedKeys.v14060, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove93), (EN.Certificate.SharedKeys.v14132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove85), (EN.Certificate.SharedKeys.v15267, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove86), (EN.Certificate.SharedKeys.v14267, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove98), (EN.Certificate.SharedKeys.v15298, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove120), (EN.Certificate.SharedKeys.v15343, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove121), (EN.Certificate.SharedKeys.v15713, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove88), (EN.Certificate.SharedKeys.v14363, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (EN.Certificate.SharedKeys.v15522, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove11), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (EN.Certificate.SharedKeys.v15676, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15846, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15866, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove15), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1226627) 33554432, #[(⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03672, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove0), (EN.Certificate.SharedKeys.v12213, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove1), (EN.Certificate.SharedKeys.v14118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove2), (EN.Certificate.SharedKeys.v14160, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove3), (EN.Certificate.SharedKeys.v15274, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove89), (EN.Certificate.SharedKeys.v14313, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove5), (EN.Certificate.SharedKeys.v15312, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove6), (EN.Certificate.SharedKeys.v15350, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove7), (EN.Certificate.SharedKeys.v15719, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove8), (EN.Certificate.SharedKeys.v14363, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove100), (EN.Certificate.SharedKeys.v15522, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove10), (EN.Certificate.SharedKeys.v15584, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove11), (EN.Certificate.SharedKeys.v15823, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove124), (EN.Certificate.SharedKeys.v15676, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove13), (EN.Certificate.SharedKeys.v15846, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove96), (EN.Certificate.SharedKeys.v15866, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove15), (EN.Certificate.SharedKeys.v15899, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove122)]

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
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-310853) 67108864, #[(⟨6, 1791, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1791, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15359, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114687, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09467, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove17), (EN.Certificate.SharedKeys.v17913, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove18), (EN.Certificate.SharedKeys.v19883, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove19), (EN.Certificate.SharedKeys.v19885, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove20), (EN.Certificate.SharedKeys.v21085, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove21), (EN.Certificate.SharedKeys.v23159, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove22), (EN.Certificate.SharedKeys.v27275, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove113), (EN.Certificate.SharedKeys.v27278, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove114), (EN.Certificate.SharedKeys.v31278, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove25), (EN.Certificate.SharedKeys.v23166, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove26), (EN.Certificate.SharedKeys.v27277, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove115), (EN.Certificate.SharedKeys.v27279, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove116), (EN.Certificate.SharedKeys.v31279, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove29), (EN.Certificate.SharedKeys.v30743, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove30), (EN.Certificate.SharedKeys.v37003, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove31), (EN.Certificate.SharedKeys.v37004, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove119), (EN.Certificate.SharedKeys.v38125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove33), (EN.Certificate.SharedKeys.v34855, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove34), (EN.Certificate.SharedKeys.v35439, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove35), (EN.Certificate.SharedKeys.v35440, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove36), (EN.Certificate.SharedKeys.v36127, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove37), (EN.Certificate.SharedKeys.v38714, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove38), (EN.Certificate.SharedKeys.v39787, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove39), (EN.Certificate.SharedKeys.v39789, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove40), (EN.Certificate.SharedKeys.v40333, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove41), (EN.Certificate.SharedKeys.v38715, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove42), (EN.Certificate.SharedKeys.v39788, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove43), (EN.Certificate.SharedKeys.v39790, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove44), (EN.Certificate.SharedKeys.v40334, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove45), (EN.Certificate.SharedKeys.v40545, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove46), (EN.Certificate.SharedKeys.v40826, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove47), (EN.Certificate.SharedKeys.v40827, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove48), (EN.Certificate.SharedKeys.v40895, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11568
end
