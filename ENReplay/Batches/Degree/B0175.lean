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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11136
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P025
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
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
namespace EN.Certificate.ReplayDegreeRows.Rows11200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5961543) 67108864, #[(⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08512, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11299, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11324, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11857, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11370, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v14939, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v14977, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11391, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v14953, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v14984, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11878, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15615, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15872, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-331721) 33554432, #[(⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03595, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09241, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11324, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11511, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11857, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13652, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14977, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove212), (EN.Certificate.SharedKeys.v15551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13751, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14984, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15615, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove213), (EN.Certificate.SharedKeys.v15872, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-417991) 33554432, #[(⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03594, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09253, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove214), (EN.Certificate.SharedKeys.v11370, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13693, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14939, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13652, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14977, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove212), (EN.Certificate.SharedKeys.v15551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11572, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove215), (EN.Certificate.SharedKeys.v11878, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15223, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15615, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove213), (EN.Certificate.SharedKeys.v15872, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1280687) 67108864, #[(⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03593, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09341, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove207), (EN.Certificate.SharedKeys.v11391, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v13721, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14953, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v13751, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14984, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11572, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove215), (EN.Certificate.SharedKeys.v11878, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15223, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15615, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove213), (EN.Certificate.SharedKeys.v15872, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2020605) 67108864, #[(⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09216, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17872, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19767, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21046, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23026, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27127, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27202, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27204, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31193, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36917, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36970, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38074, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34804, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35299, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35349, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38553, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39368, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39535, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38554, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39369, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39536, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40427, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40669, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40812, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-262561) 67108864, #[(⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09215, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18892, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19767, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20959, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21046, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26660, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27127, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26662, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31027, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31193, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35652, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36917, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38074, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34967, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35299, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35916, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39277, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39368, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40015, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39278, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39369, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40016, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40558, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40736, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40812, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-630755) 33554432, #[(⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09214, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19339, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19807, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20959, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21046, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26853, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27202, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26855, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27204, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31027, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31193, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36970, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38074, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35349, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35916, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39444, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39535, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40015, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39445, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39536, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40016, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40632, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40669, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40736, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40812, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1409375) 67108864, #[(⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09213, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23026, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26660, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27127, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26853, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27202, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (EN.Certificate.SharedKeys.v31025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28943, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35652, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36917, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36970, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38074, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38503, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38553, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39277, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39368, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39444, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39535, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40015, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40372, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40427, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40558, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40632, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40669, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40736, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40812, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1128075) 67108864, #[(⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09212, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22561, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (EN.Certificate.SharedKeys.v23030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v26662, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v26855, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27204, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (EN.Certificate.SharedKeys.v31027, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31193, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v28943, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35652, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36917, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36970, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (EN.Certificate.SharedKeys.v38033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38074, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38504, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38554, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39278, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39369, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39445, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39536, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40016, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40372, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40427, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40558, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40632, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40669, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40736, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40812, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-350655) 67108864, #[(⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09211, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34721, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34804, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34967, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35299, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35349, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35916, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38503, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38553, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39277, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39368, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39444, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39535, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40015, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38504, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38554, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39278, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39369, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39445, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39536, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40016, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40372, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40427, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40558, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40632, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40669, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40736, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40812, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1793535) 67108864, #[(⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03608, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09223, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove137), (EN.Certificate.SharedKeys.v11426, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13627, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v15048, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13728, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v15074, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove210), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove216), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11531, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11886, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15681, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-362663) 33554432, #[(⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03614, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08526, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11424, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11471, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11426, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v15048, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15074, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove210), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11472, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v15071, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11886, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15681, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-631937) 67108864, #[(⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03607, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09349, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove207), (EN.Certificate.SharedKeys.v11472, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v13724, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v15071, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v13823, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v15123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove217), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11531, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11886, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15681, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-34953) 2097152, #[(⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03611, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09220, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (EN.Certificate.SharedKeys.v11424, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13627, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v15048, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove216), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13724, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v15071, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove217), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1210465) 67108864, #[(⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03610, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09348, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11471, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13728, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v15074, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove210), (EN.Certificate.SharedKeys.v15130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove216), (EN.Certificate.SharedKeys.v15635, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13823, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v15123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove217), (EN.Certificate.SharedKeys.v15678, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15203, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15681, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15801, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-388979) 33554432, #[(⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09223, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17873, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19768, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19810, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21047, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23010, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23031, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31207, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35316, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35367, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36060, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38555, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39370, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39539, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38565, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39381, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40428, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40600, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40671, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-308645) 16777216, #[(⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09222, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18911, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19768, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20961, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21047, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26663, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26673, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31040, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31207, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35316, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35926, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36060, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39279, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39370, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40017, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39290, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39381, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40600, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40737, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-183643) 33554432, #[(⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09221, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19342, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19810, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20961, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21047, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26839, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26860, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31040, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31207, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35367, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35926, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36060, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39448, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39539, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40017, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39459, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40634, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40671, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40737, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-359121) 67108864, #[(⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09220, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22547, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23010, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26663, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26839, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38505, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (EN.Certificate.SharedKeys.v38555, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39279, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39370, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39448, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39539, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40017, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40373, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40428, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40600, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40634, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40671, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40737, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-59893) 16777216, #[(⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09219, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22562, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (EN.Certificate.SharedKeys.v23031, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v26673, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v26860, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31040, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31207, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30585, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36918, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38034, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38075, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38511, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38565, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39290, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39381, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39459, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40373, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40428, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40600, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40634, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40671, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40737, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1638173) 67108864, #[(⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35316, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35367, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35926, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36060, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38505, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (EN.Certificate.SharedKeys.v38555, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39279, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39370, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39448, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39539, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40017, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38511, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38565, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39290, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39381, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39459, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40029, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40373, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40428, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40600, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40634, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40671, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40737, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-169675) 16777216, #[(⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03626, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09229, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (EN.Certificate.SharedKeys.v11432, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11537, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11892, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13641, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v15055, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15144, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove216), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13641, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v15055, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15144, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove217), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15156, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15806, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15882, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-739515) 67108864, #[(⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03630, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08532, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11432, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11892, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11444, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v15055, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15097, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove210), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11444, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v15055, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15097, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove220), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11896, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15684, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15882, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-685951) 33554432, #[(⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03625, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09355, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11478, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11537, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11892, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13764, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v15097, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove210), (EN.Certificate.SharedKeys.v15144, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove216), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13764, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove221), (EN.Certificate.SharedKeys.v15097, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove220), (EN.Certificate.SharedKeys.v15144, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove217), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15684, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15806, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15882, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2045331) 67108864, #[(⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03624, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove136), (EN.Certificate.SharedKeys.v09261, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove137), (EN.Certificate.SharedKeys.v11444, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13641, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v15055, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13764, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v15097, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove210), (EN.Certificate.SharedKeys.v15144, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove216), (EN.Certificate.SharedKeys.v15650, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11548, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11896, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15156, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15655, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15211, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15684, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15806, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove204), (EN.Certificate.SharedKeys.v15882, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2045331) 67108864, #[(⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 10, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-584385) 67108864, #[(⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09229, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17874, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19769, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21048, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30586, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36965, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38076, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34814, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35317, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35368, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36061, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39540, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39540, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40429, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40672, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40814, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-750601) 33554432, #[(⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09228, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18912, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19769, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20962, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21048, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35662, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38076, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34995, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35317, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35927, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36061, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39280, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39280, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40560, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40738, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40814, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-695205) 67108864, #[(⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114556, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09227, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19343, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19811, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20962, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21048, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26841, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26841, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36965, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38076, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35209, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35368, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35927, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36061, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39449, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39540, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39449, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39540, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40635, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40672, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40738, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40814, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-405775) 67108864, #[(⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09226, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove196), (EN.Certificate.SharedKeys.v22549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23012, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26841, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31197, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28923, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30586, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35662, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36919, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36864, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36965, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38076, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38506, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39280, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39449, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39540, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40374, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40429, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40560, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40635, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40672, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40738, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40814, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-405775) 67108864, #[(⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3205497) 67108864, #[(⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09225, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34730, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34814, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34995, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35317, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35209, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35368, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35927, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36061, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38506, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39280, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39449, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39540, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38506, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39280, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39371, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39449, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39540, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40374, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40429, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40560, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40635, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40672, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40738, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40814, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-359247) 67108864, #[(⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09236, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17875, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19771, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21049, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23014, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27133, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34808, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35310, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36053, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39372, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39541, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39382, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40430, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40602, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40673, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40815, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-692475) 33554432, #[(⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09235, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18913, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19771, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20963, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21049, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26665, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27133, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31031, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26674, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34991, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35310, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35919, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36053, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39281, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39372, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40019, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39291, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39382, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40561, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40602, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40739, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40815, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2243659) 67108864, #[(⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09234, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19344, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19813, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20963, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21049, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26842, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31031, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35203, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35919, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36053, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39450, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39541, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40019, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39460, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40636, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40673, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40739, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40815, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-41237) 67108864, #[(⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09233, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23014, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26665, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27133, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26842, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31031, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31198, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38507, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39281, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39372, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39450, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39541, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40019, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40375, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40430, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40561, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40602, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40636, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40673, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40739, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40815, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-78885) 67108864, #[(⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09232, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22563, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (EN.Certificate.SharedKeys.v23033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v26674, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v26861, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27210, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31041, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31208, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30589, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35664, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36921, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36967, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38036, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38077, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38512, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39291, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39382, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39460, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40375, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40430, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40561, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40602, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40636, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40673, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40739, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40815, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3309565) 67108864, #[(⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09231, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34724, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34808, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34991, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35310, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35203, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35361, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35919, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36053, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38507, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38557, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39281, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39372, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39450, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39541, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40019, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38512, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39291, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39382, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39460, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40030, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40375, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40430, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40561, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40602, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40636, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40673, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40739, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40815, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2439043) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03591, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09243, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11325, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11510, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11856, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13655, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14979, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13754, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14986, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15617, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (199649) 16777216, #[(⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03600, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08511, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11298, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11325, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11856, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11369, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v14937, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v14979, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11390, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v14951, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v14986, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15617, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (247441) 33554432, #[(⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03595, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09214, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (EN.Certificate.SharedKeys.v11298, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11510, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11856, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13690, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14937, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13718, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14951, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15221, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5126615) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03590, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09254, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove214), (EN.Certificate.SharedKeys.v11369, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13690, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14937, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13655, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14979, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15550, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11573, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove215), (EN.Certificate.SharedKeys.v11877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15221, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15617, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-246783) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03589, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09340, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove207), (EN.Certificate.SharedKeys.v11390, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v13718, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14951, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v13754, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14986, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15556, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11573, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove215), (EN.Certificate.SharedKeys.v11877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15221, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15597, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15194, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15617, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-85937) 8388608, #[(⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09243, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17876, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19772, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19814, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21050, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27202, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27145, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27212, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31209, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30596, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36925, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36970, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38079, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34815, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35318, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35369, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36062, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38560, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39376, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39545, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38569, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39386, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39555, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40434, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40606, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40677, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (226669) 33554432, #[(⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09242, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18896, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19772, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21050, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26667, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31032, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26676, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27145, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31042, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31209, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35656, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36925, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38079, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34973, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35318, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35928, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36062, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39285, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39376, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39295, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39386, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40565, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40606, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40740, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (560273) 16777216, #[(⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09241, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19339, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove223), (EN.Certificate.SharedKeys.v19814, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20964, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21050, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26844, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27202, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31032, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27212, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31042, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31209, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36869, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36970, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38079, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove224), (EN.Certificate.SharedKeys.v35369, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35928, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36062, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39454, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39545, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39464, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39555, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40640, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40677, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40740, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1107) 2097152, #[(⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09240, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22551, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (EN.Certificate.SharedKeys.v23018, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26667, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26844, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27202, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31032, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28929, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30596, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35656, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36925, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36869, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36970, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38079, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38509, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38560, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39285, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39376, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39454, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39545, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40379, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40434, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40565, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40606, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40640, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40677, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40740, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5469) 33554432, #[(⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09239, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (EN.Certificate.SharedKeys.v23037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v26676, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27145, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v26863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27212, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31042, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31209, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v28929, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30596, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35656, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36925, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36869, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36970, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38079, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38515, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38569, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39295, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39386, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39464, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39555, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40379, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40434, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40565, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40606, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40640, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40677, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40740, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (889573) 67108864, #[(⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09238, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34731, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34815, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34973, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35318, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35199, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove224), (EN.Certificate.SharedKeys.v35369, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35928, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36062, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38509, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (EN.Certificate.SharedKeys.v38560, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39285, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39376, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39454, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39545, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40024, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38515, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38569, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39295, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39386, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39464, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39555, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40035, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40379, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40434, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40565, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40606, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40640, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40677, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40740, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-17881) 33554432, #[(⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1789, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09250, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove137), (EN.Certificate.SharedKeys.v11365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13633, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14917, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13761, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v14999, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11569, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11873, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15587, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15239, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15625, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-693685) 67108864, #[(⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03578, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08503, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11284, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11336, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11849, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11365, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v14917, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v14999, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11385, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v14922, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15011, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15541, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11873, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15587, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15625, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (99105) 33554432, #[(⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03565, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09335, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove207), (EN.Certificate.SharedKeys.v11385, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v13670, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14922, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v13816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v15011, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15541, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11569, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove138), (EN.Certificate.SharedKeys.v11873, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15587, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15239, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15625, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (41141) 16777216, #[(⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03573, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove108), (EN.Certificate.SharedKeys.v11284, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11490, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11849, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13633, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14917, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v15135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13670, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14922, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15541, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15587, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-635) 67108864, #[(⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03569, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09314, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11336, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11490, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11849, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13761, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove205), (EN.Certificate.SharedKeys.v14999, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15536, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v15011, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15541, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15239, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15625, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15809, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15863, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1085809) 67108864, #[(⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09250, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v17877, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (EN.Certificate.SharedKeys.v19773, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v19818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v21051, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v23015, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v27134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v27205, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v23038, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v27146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v27217, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31211, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v30590, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v35320, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35373, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v36064, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38561, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39377, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39548, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38571, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39388, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40435, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40607, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40680, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (540955) 67108864, #[(⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09249, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v18902, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (EN.Certificate.SharedKeys.v19773, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (EN.Certificate.SharedKeys.v20965, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21051, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26666, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v31033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26677, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v31045, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31211, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v35644, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v38038, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v34985, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35320, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35930, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36064, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39377, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v40025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39297, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39388, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v40037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40607, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40741, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-188783) 67108864, #[(⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09248, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v19348, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (EN.Certificate.SharedKeys.v19818, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (EN.Certificate.SharedKeys.v20965, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (EN.Certificate.SharedKeys.v21051, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (EN.Certificate.SharedKeys.v26847, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27205, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v26868, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27217, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31045, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31211, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38038, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v35212, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35373, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35930, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36064, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v39457, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39548, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v39468, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40643, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40680, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40741, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-329331) 67108864, #[(⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09247, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22548, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove225), (EN.Certificate.SharedKeys.v23015, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (EN.Certificate.SharedKeys.v26666, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (EN.Certificate.SharedKeys.v27134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (EN.Certificate.SharedKeys.v26847, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (EN.Certificate.SharedKeys.v27205, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (EN.Certificate.SharedKeys.v31033, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (EN.Certificate.SharedKeys.v31200, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (EN.Certificate.SharedKeys.v28920, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30590, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35644, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38038, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38495, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (EN.Certificate.SharedKeys.v38561, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39377, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39457, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39548, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v40380, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40435, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40607, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40643, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40680, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40741, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-470279) 67108864, #[(⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09246, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v22567, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (EN.Certificate.SharedKeys.v23038, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (EN.Certificate.SharedKeys.v26677, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (EN.Certificate.SharedKeys.v27146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (EN.Certificate.SharedKeys.v26868, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (EN.Certificate.SharedKeys.v27217, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (EN.Certificate.SharedKeys.v31045, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (EN.Certificate.SharedKeys.v31211, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (EN.Certificate.SharedKeys.v28920, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (EN.Certificate.SharedKeys.v30590, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (EN.Certificate.SharedKeys.v35644, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (EN.Certificate.SharedKeys.v36922, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (EN.Certificate.SharedKeys.v36971, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (EN.Certificate.SharedKeys.v38038, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (EN.Certificate.SharedKeys.v38080, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (EN.Certificate.SharedKeys.v38516, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38571, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39297, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39388, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39468, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40380, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40435, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40607, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40643, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40680, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40741, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-611061) 67108864, #[(⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09245, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (EN.Certificate.SharedKeys.v34732, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (EN.Certificate.SharedKeys.v34816, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (EN.Certificate.SharedKeys.v34985, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (EN.Certificate.SharedKeys.v35320, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (EN.Certificate.SharedKeys.v35212, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (EN.Certificate.SharedKeys.v35373, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (EN.Certificate.SharedKeys.v35930, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (EN.Certificate.SharedKeys.v36064, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (EN.Certificate.SharedKeys.v38495, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (EN.Certificate.SharedKeys.v38561, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (EN.Certificate.SharedKeys.v39286, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (EN.Certificate.SharedKeys.v39377, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (EN.Certificate.SharedKeys.v39457, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (EN.Certificate.SharedKeys.v39548, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (EN.Certificate.SharedKeys.v40025, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (EN.Certificate.SharedKeys.v40130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (EN.Certificate.SharedKeys.v38516, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (EN.Certificate.SharedKeys.v38571, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (EN.Certificate.SharedKeys.v39297, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (EN.Certificate.SharedKeys.v39388, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (EN.Certificate.SharedKeys.v39468, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (EN.Certificate.SharedKeys.v39559, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (EN.Certificate.SharedKeys.v40037, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (EN.Certificate.SharedKeys.v40142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (EN.Certificate.SharedKeys.v40380, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (EN.Certificate.SharedKeys.v40435, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (EN.Certificate.SharedKeys.v40566, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (EN.Certificate.SharedKeys.v40607, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (EN.Certificate.SharedKeys.v40643, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (EN.Certificate.SharedKeys.v40680, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (EN.Certificate.SharedKeys.v40741, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (EN.Certificate.SharedKeys.v40817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3218321) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1789, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03587, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09257, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove214), (EN.Certificate.SharedKeys.v11372, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v13692, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove112), (EN.Certificate.SharedKeys.v14938, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v13654, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14978, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15160, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11576, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove215), (EN.Certificate.SharedKeys.v11880, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15225, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15619, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15870, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (309147) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03599, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v08510, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove124), (EN.Certificate.SharedKeys.v11297, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove109), (EN.Certificate.SharedKeys.v11323, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11855, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v11372, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove126), (EN.Certificate.SharedKeys.v14938, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove113), (EN.Certificate.SharedKeys.v14978, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v11392, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v14950, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v14983, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15554, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11880, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15619, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15870, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1199751) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03586, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09342, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove207), (EN.Certificate.SharedKeys.v11392, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove128), (EN.Certificate.SharedKeys.v13717, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove116), (EN.Certificate.SharedKeys.v14950, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove117), (EN.Certificate.SharedKeys.v13750, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14983, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15554, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v11576, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove215), (EN.Certificate.SharedKeys.v11880, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove130), (EN.Certificate.SharedKeys.v15225, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove203), (EN.Certificate.SharedKeys.v15601, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove121), (EN.Certificate.SharedKeys.v15196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15619, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15870, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-6300283) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03590, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove107), (EN.Certificate.SharedKeys.v09240, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove132), (EN.Certificate.SharedKeys.v11323, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove125), (EN.Certificate.SharedKeys.v11508, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove110), (EN.Certificate.SharedKeys.v11855, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove111), (EN.Certificate.SharedKeys.v13654, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove133), (EN.Certificate.SharedKeys.v14978, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove127), (EN.Certificate.SharedKeys.v15160, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove114), (EN.Certificate.SharedKeys.v15549, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove115), (EN.Certificate.SharedKeys.v13750, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove134), (EN.Certificate.SharedKeys.v14983, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove129), (EN.Certificate.SharedKeys.v15170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove118), (EN.Certificate.SharedKeys.v15554, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove119), (EN.Certificate.SharedKeys.v15196, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove206), (EN.Certificate.SharedKeys.v15619, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove131), (EN.Certificate.SharedKeys.v15817, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove222), (EN.Certificate.SharedKeys.v15870, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove123)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11248
end
