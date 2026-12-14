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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11328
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
namespace EN.Certificate.ReplayDegreeRows.Rows11328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1656227) 67108864, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1789, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03550, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09310, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove1), (EN.Certificate.SharedKeys.v11312, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v13713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14903, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v13813, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v14965, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15186, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15529, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15181, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove11), (EN.Certificate.SharedKeys.v15524, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15188, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove13), (EN.Certificate.SharedKeys.v15530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15808, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove15), (EN.Certificate.SharedKeys.v15844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-670851) 33554432, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03558, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v08491, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove17), (EN.Certificate.SharedKeys.v11270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11309, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v11272, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v14889, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v14902, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (EN.Certificate.SharedKeys.v15521, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11312, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v14903, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v14965, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15529, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15524, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-156277) 33554432, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03552, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09207, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove25), (EN.Certificate.SharedKeys.v11272, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v13684, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14889, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v13711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v14902, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (EN.Certificate.SharedKeys.v15177, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15521, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15181, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove11), (EN.Certificate.SharedKeys.v15524, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15188, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove13), (EN.Certificate.SharedKeys.v15530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15808, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove15), (EN.Certificate.SharedKeys.v15844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-35929) 33554432, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03555, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove29), (EN.Certificate.SharedKeys.v09205, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove30), (EN.Certificate.SharedKeys.v11270, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11520, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13684, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14889, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15177, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15521, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13713, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14903, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15186, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15529, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15181, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove11), (EN.Certificate.SharedKeys.v15524, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15808, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove15), (EN.Certificate.SharedKeys.v15844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1504767) 33554432, #[(⟨5, 495, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03554, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove32), (EN.Certificate.SharedKeys.v11309, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11520, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13711, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v14902, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove23), (EN.Certificate.SharedKeys.v15177, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15521, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13813, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v14965, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15186, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15529, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15188, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove13), (EN.Certificate.SharedKeys.v15530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15808, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove15), (EN.Certificate.SharedKeys.v15844, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-699969) 67108864, #[(⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09310, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v17887, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove34), (EN.Certificate.SharedKeys.v19790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v19834, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v21060, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v23058, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v27169, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v27227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v23071, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v27176, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v27228, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v30621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v36946, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36979, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove48), (EN.Certificate.SharedKeys.v38094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34822, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v35327, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35379, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v36072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39422, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39593, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40186, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38597, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39423, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39594, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40187, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40458, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (54411) 33554432, #[(⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09309, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v18894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove66), (EN.Certificate.SharedKeys.v19790, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v20978, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21060, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27169, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v31060, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26698, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27176, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v31062, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v35643, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36946, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v38050, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35327, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35938, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39331, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39422, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v40081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40186, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39332, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39423, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v40082, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40187, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40576, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40750, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-231289) 16777216, #[(⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09308, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v19341, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove82), (EN.Certificate.SharedKeys.v19834, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v20978, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21060, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26887, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31060, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26889, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27228, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31062, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v36898, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36979, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove48), (EN.Certificate.SharedKeys.v38050, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v35200, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35379, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35938, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39502, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39593, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40186, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39503, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39594, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40082, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40187, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40750, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (29839) 16777216, #[(⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09307, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22560, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove90), (EN.Certificate.SharedKeys.v23058, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v26691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27169, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v26887, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31060, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31223, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v28938, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35643, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36946, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36898, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36979, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove48), (EN.Certificate.SharedKeys.v38050, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38502, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39331, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39422, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39502, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39593, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40186, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v40403, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40458, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40576, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40750, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1325091) 67108864, #[(⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09306, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22575, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove94), (EN.Certificate.SharedKeys.v23071, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v26698, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27176, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v26889, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27228, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31062, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v28938, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35643, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36946, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36898, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36979, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove48), (EN.Certificate.SharedKeys.v38050, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38094, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38529, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38597, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39332, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39423, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39503, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39594, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40082, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40187, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40403, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40458, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40576, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40750, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (14437) 67108864, #[(⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09305, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v34738, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove96), (EN.Certificate.SharedKeys.v34822, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v34971, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35327, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35200, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35379, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35938, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38502, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38596, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39331, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39422, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39502, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39593, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40186, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38529, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38597, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39332, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39423, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39503, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39594, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40082, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40187, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40403, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40458, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40576, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40617, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40750, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-898129) 67108864, #[(⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1789, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03570, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09317, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove32), (EN.Certificate.SharedKeys.v11338, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11492, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11850, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove97), (EN.Certificate.SharedKeys.v13760, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v15000, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13820, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v15014, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15150, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15543, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove99), (EN.Certificate.SharedKeys.v15237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove101), (EN.Certificate.SharedKeys.v15810, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1527935) 67108864, #[(⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03579, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v08504, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove17), (EN.Certificate.SharedKeys.v11285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11338, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11850, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove97), (EN.Certificate.SharedKeys.v11362, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v14916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15000, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11383, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v14923, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15014, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15543, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove99), (EN.Certificate.SharedKeys.v11870, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove103), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove101), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-320647) 33554432, #[(⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03574, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09188, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove30), (EN.Certificate.SharedKeys.v11285, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11492, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11850, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove97), (EN.Certificate.SharedKeys.v13631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13671, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14923, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15150, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15543, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove99), (EN.Certificate.SharedKeys.v15178, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15810, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-104773) 33554432, #[(⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03569, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09246, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove25), (EN.Certificate.SharedKeys.v11362, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v13631, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14916, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v13760, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v15000, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15136, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15537, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11565, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11870, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove103), (EN.Certificate.SharedKeys.v15178, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove101), (EN.Certificate.SharedKeys.v15810, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1374607) 33554432, #[(⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03568, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09333, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove1), (EN.Certificate.SharedKeys.v11383, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v13671, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14923, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v13820, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v15014, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15150, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15543, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove99), (EN.Certificate.SharedKeys.v11565, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11870, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove103), (EN.Certificate.SharedKeys.v15178, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15583, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15623, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove101), (EN.Certificate.SharedKeys.v15810, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove102), (EN.Certificate.SharedKeys.v15864, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-997651) 33554432, #[(⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09317, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v17888, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove34), (EN.Certificate.SharedKeys.v19792, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v19832, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v21061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v23063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v27178, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v27224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v23072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v27180, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v27226, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31226, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v30626, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36978, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34823, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v35328, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35378, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v36074, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38598, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39424, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39591, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40188, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38599, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39425, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39592, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40189, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40459, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-37831) 16777216, #[(⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09316, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v18898, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove66), (EN.Certificate.SharedKeys.v19792, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v20980, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26700, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27178, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v31063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26702, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27180, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v31065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31226, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v35657, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34974, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35328, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35940, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36074, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39333, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39424, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v40083, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40188, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39334, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39425, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v40084, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40189, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40577, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40751, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2381379) 67108864, #[(⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09315, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v19336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove82), (EN.Certificate.SharedKeys.v19832, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v20980, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21061, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26878, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26885, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27226, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31226, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v36890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36978, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v35196, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35378, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35940, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36074, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39500, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39591, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40083, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40188, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39501, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39592, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40084, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40189, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40751, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-183525) 8388608, #[(⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09314, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22567, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove90), (EN.Certificate.SharedKeys.v23063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v26700, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27178, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v26878, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31225, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v28945, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30626, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35657, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36978, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38516, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38598, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39333, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39424, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39500, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39591, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40083, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40188, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v40404, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40459, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40577, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40751, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1720613) 33554432, #[(⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09313, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22576, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove94), (EN.Certificate.SharedKeys.v23072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v26702, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27180, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v26885, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27226, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31226, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v28945, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30626, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35657, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36978, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38052, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38097, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove108), (EN.Certificate.SharedKeys.v38599, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39334, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39425, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39501, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39592, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40084, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40189, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40404, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40459, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40577, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40751, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-981715) 33554432, #[(⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09312, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v34739, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove96), (EN.Certificate.SharedKeys.v34823, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v34974, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35328, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35196, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35378, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35940, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36074, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38516, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38598, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39333, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39424, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39500, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39591, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40083, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40188, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove108), (EN.Certificate.SharedKeys.v38599, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39334, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39425, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39501, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39592, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40084, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40189, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40404, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40459, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40577, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40688, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40751, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-159605) 16777216, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03522, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09324, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove1), (EN.Certificate.SharedKeys.v11345, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v13666, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14884, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v13807, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v14959, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15129, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15511, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove11), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove13), (EN.Certificate.SharedKeys.v15612, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15799, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-406235) 33554432, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03532, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v08480, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove17), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11303, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v11344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v14882, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15510, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11345, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v14884, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v14959, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15511, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15612, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-103541) 16777216, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03523, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09322, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove25), (EN.Certificate.SharedKeys.v11344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v13663, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14882, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v13804, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove110), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15127, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15510, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove11), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove13), (EN.Certificate.SharedKeys.v15612, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15799, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-310273) 67108864, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03528, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09180, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove30), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11483, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13663, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14882, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15127, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15510, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13666, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14884, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15129, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15511, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15243, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove11), (EN.Certificate.SharedKeys.v15569, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15799, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-237527) 16777216, #[(⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03525, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09300, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove32), (EN.Certificate.SharedKeys.v11303, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11483, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13804, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove110), (EN.Certificate.SharedKeys.v14957, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15127, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15510, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13807, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v14959, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15129, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15511, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove13), (EN.Certificate.SharedKeys.v15612, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15799, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15833, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-780697) 67108864, #[(⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09324, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v17889, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove34), (EN.Certificate.SharedKeys.v19793, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v19842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v21062, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v23055, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v27168, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v27235, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v23073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v27181, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31235, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v30615, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v36943, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36981, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34825, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v35334, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35390, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v36081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39426, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39602, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40190, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38604, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39430, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39604, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40460, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40828, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-324503) 67108864, #[(⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09323, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v18899, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove66), (EN.Certificate.SharedKeys.v19793, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v20982, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21062, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27168, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v31067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27181, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31235, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v35640, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36943, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v38054, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34982, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35334, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35947, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39426, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v40085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40190, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39339, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39430, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v40089, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40578, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40752, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40828, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-12175) 33554432, #[(⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09322, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v19353, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove111), (EN.Certificate.SharedKeys.v19842, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v20982, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21062, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26899, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27235, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26904, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31235, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v36903, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36981, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38054, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v35215, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove112), (EN.Certificate.SharedKeys.v35390, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35947, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39511, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39602, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40190, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39513, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39604, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40089, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40652, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40752, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40828, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-942657) 67108864, #[(⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09321, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22553, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove90), (EN.Certificate.SharedKeys.v23055, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27168, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v26899, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27235, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31067, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31228, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v28930, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30615, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35640, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36943, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36903, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36981, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38054, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38494, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39426, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39511, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39602, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40190, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v40405, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40460, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40578, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40652, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40752, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40828, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-37757) 8388608, #[(⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09320, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22574, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove113), (EN.Certificate.SharedKeys.v23073, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v26703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27181, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v26904, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31080, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31235, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v28930, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30615, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35640, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36943, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36903, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36981, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38054, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38098, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38604, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39339, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39430, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39513, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39604, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40089, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40405, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40460, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40578, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40652, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40752, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40828, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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

end EN.Certificate.ReplayDegreeRows.Rows11344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1564551) 67108864, #[(⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09319, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v34741, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove96), (EN.Certificate.SharedKeys.v34825, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v34982, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35334, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35215, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove112), (EN.Certificate.SharedKeys.v35390, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35947, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38494, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39426, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39511, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39602, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40190, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38528, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38604, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39339, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39430, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39513, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39604, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40089, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40194, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40405, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40460, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40578, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40652, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40752, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40828, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1075439) 67108864, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1789, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03538, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09330, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove1), (EN.Certificate.SharedKeys.v11351, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v13706, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14896, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v13706, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v14896, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15155, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15517, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11867, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove11), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove13), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15803, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove15), (EN.Certificate.SharedKeys.v15839, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-478791) 67108864, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03545, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v08486, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove17), (EN.Certificate.SharedKeys.v11264, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11264, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11838, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v11350, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v14894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v14894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15516, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11351, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v14896, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v14896, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15517, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11867, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15839, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1705963) 67108864, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03539, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09328, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove25), (EN.Certificate.SharedKeys.v11350, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v13703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v13703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove110), (EN.Certificate.SharedKeys.v14894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15153, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15516, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11867, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove11), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove13), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15803, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove15), (EN.Certificate.SharedKeys.v15839, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-43299) 4194304, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03541, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove114), (EN.Certificate.SharedKeys.v09199, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove30), (EN.Certificate.SharedKeys.v11264, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11502, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11838, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13703, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15153, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15516, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13706, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14896, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15155, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15517, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15249, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove11), (EN.Certificate.SharedKeys.v15580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15803, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove15), (EN.Certificate.SharedKeys.v15839, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-43299) 4194304, #[(⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-315195) 67108864, #[(⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09330, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v17890, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove34), (EN.Certificate.SharedKeys.v19794, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v19843, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v21063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v23059, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v27170, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v27236, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v23059, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v27170, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v27236, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v30618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v36944, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36982, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove48), (EN.Certificate.SharedKeys.v38099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v35335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35391, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v36082, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40461, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40829, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (129479) 67108864, #[(⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09329, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v18900, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove66), (EN.Certificate.SharedKeys.v19794, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v20983, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27170, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v31069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27170, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v31069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v35641, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36944, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v38055, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34983, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35948, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36082, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40579, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40753, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40829, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-348317) 67108864, #[(⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09328, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v19354, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove111), (EN.Certificate.SharedKeys.v19843, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v20983, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21063, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26901, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27236, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26901, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27236, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove44), (EN.Certificate.SharedKeys.v31069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v36905, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36982, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove48), (EN.Certificate.SharedKeys.v38055, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v35216, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove112), (EN.Certificate.SharedKeys.v35391, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35948, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36082, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39512, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39512, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40653, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40753, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40829, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (230075) 67108864, #[(⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09327, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove115), (EN.Certificate.SharedKeys.v22559, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove90), (EN.Certificate.SharedKeys.v23059, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v26692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27170, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v26901, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27236, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove40), (EN.Certificate.SharedKeys.v31069, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31230, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v28933, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35641, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36944, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36905, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36982, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove48), (EN.Certificate.SharedKeys.v38055, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38099, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39512, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v40406, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40461, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40579, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40653, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40753, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40829, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (230075) 67108864, #[(⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1144713) 67108864, #[(⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09326, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v34742, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove96), (EN.Certificate.SharedKeys.v34826, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v34983, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35216, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove112), (EN.Certificate.SharedKeys.v35391, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35948, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36082, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39512, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38500, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38601, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39427, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39512, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40086, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40191, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40406, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40461, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40579, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40620, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40653, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove89), (EN.Certificate.SharedKeys.v40690, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove64), (EN.Certificate.SharedKeys.v40753, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40829, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-900791) 33554432, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1789, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03563, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove1), (EN.Certificate.SharedKeys.v11386, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v13673, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14924, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v13819, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v15013, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15148, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15542, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11568, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11872, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15181, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15586, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15238, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15808, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-968311) 67108864, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03577, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v08502, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove17), (EN.Certificate.SharedKeys.v11283, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11848, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v11364, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v14915, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v14997, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15534, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11386, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v14924, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15013, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15542, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11872, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15586, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (379577) 67108864, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03565, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09248, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove25), (EN.Certificate.SharedKeys.v11364, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v13630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14915, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v13758, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v14997, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15134, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15534, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11568, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove9), (EN.Certificate.SharedKeys.v11872, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15181, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15586, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15238, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15808, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-88531) 67108864, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03572, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09186, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove30), (EN.Certificate.SharedKeys.v11283, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11489, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11848, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13630, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14915, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15134, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15534, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13673, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14924, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15148, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15542, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15181, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15586, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15808, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-104621) 4194304, #[(⟨5, 495, 0, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03568, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09313, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove32), (EN.Certificate.SharedKeys.v11335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11489, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11848, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13758, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove27), (EN.Certificate.SharedKeys.v14997, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15134, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15534, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13819, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v15013, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15148, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15542, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15238, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15624, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15808, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15862, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1281875) 67108864, #[(⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v17891, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove34), (EN.Certificate.SharedKeys.v19796, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v19838, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v21064, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v23056, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v27172, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v27227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31231, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v23074, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v27185, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v27234, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v30616, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v36948, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36979, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38102, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v35336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35387, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v36084, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39428, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39597, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39432, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39601, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-437873) 67108864, #[(⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v18905, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove66), (EN.Certificate.SharedKeys.v19796, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v20985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21064, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26694, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27172, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v31070, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31231, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26707, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27185, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v31083, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v35645, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36948, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v38057, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38102, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34987, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35950, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36084, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39428, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39341, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39432, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (74053) 16777216, #[(⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09335, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v19348, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove82), (EN.Certificate.SharedKeys.v19838, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove36), (EN.Certificate.SharedKeys.v20985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21064, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31070, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31231, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27234, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31083, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v36892, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36979, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38057, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38102, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v35212, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35387, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35950, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36084, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39506, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39597, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39510, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39601, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40654, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1507857) 67108864, #[(⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09334, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22554, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove90), (EN.Certificate.SharedKeys.v23056, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v26694, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27172, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v26881, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27227, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31070, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31231, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v28931, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30616, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35645, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36948, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36892, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36979, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38057, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38102, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39428, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39506, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39597, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40654, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2530715) 67108864, #[(⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09333, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22576, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove113), (EN.Certificate.SharedKeys.v23074, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v26707, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27185, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v26894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27234, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31083, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31237, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v28931, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30616, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35645, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36948, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36892, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove85), (EN.Certificate.SharedKeys.v36979, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove105), (EN.Certificate.SharedKeys.v38057, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38102, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39341, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39432, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39510, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39601, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40654, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1202649) 33554432, #[(⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09332, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v34743, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove96), (EN.Certificate.SharedKeys.v34827, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v34987, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35336, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35212, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove86), (EN.Certificate.SharedKeys.v35387, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove52), (EN.Certificate.SharedKeys.v35950, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36084, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38496, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38602, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39428, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39506, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39597, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40087, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40192, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove95), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39341, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39432, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39510, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39601, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40091, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40196, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40407, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40462, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40580, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40621, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40654, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove107), (EN.Certificate.SharedKeys.v40691, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove106), (EN.Certificate.SharedKeys.v40754, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40830, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2630961) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1789, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03584, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove1), (EN.Certificate.SharedKeys.v11393, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v13720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14952, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v13753, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v14985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15172, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15555, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11575, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove118), (EN.Certificate.SharedKeys.v11879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15816, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15869, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-327961) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03598, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v08509, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove17), (EN.Certificate.SharedKeys.v11296, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11322, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11854, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v11371, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v14936, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v14976, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15547, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11393, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove2), (EN.Certificate.SharedKeys.v14952, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v14985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15555, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v11879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15869, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1337807) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03586, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09255, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove119), (EN.Certificate.SharedKeys.v11371, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove21), (EN.Certificate.SharedKeys.v13689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14936, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v13651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove110), (EN.Certificate.SharedKeys.v14976, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15159, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15547, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v11575, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove118), (EN.Certificate.SharedKeys.v11879, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove10), (EN.Certificate.SharedKeys.v15224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15816, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15869, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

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
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (33379) 4194304, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03593, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09212, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove30), (EN.Certificate.SharedKeys.v11296, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove18), (EN.Certificate.SharedKeys.v11507, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11854, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13689, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove26), (EN.Certificate.SharedKeys.v14936, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove22), (EN.Certificate.SharedKeys.v15159, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15547, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13720, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove3), (EN.Certificate.SharedKeys.v14952, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove4), (EN.Certificate.SharedKeys.v15172, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15555, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15224, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove104), (EN.Certificate.SharedKeys.v15600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove12), (EN.Certificate.SharedKeys.v15816, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15869, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1135759) 67108864, #[(⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 495, 0, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03589, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove0), (EN.Certificate.SharedKeys.v09239, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove32), (EN.Certificate.SharedKeys.v11322, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove19), (EN.Certificate.SharedKeys.v11507, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove31), (EN.Certificate.SharedKeys.v11854, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove20), (EN.Certificate.SharedKeys.v13651, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove110), (EN.Certificate.SharedKeys.v14976, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove98), (EN.Certificate.SharedKeys.v15159, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove28), (EN.Certificate.SharedKeys.v15547, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove24), (EN.Certificate.SharedKeys.v13753, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove5), (EN.Certificate.SharedKeys.v14985, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove6), (EN.Certificate.SharedKeys.v15172, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove7), (EN.Certificate.SharedKeys.v15555, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove8), (EN.Certificate.SharedKeys.v15195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove100), (EN.Certificate.SharedKeys.v15618, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove14), (EN.Certificate.SharedKeys.v15816, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove109), (EN.Certificate.SharedKeys.v15869, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1597529) 67108864, #[(⟨6, 1789, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09344, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v17892, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove34), (EN.Certificate.SharedKeys.v19797, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v19839, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove120), (EN.Certificate.SharedKeys.v21065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v23060, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v27174, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v27232, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31233, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v23064, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove42), (EN.Certificate.SharedKeys.v27183, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v27229, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31236, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v30619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v36950, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36980, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove121), (EN.Certificate.SharedKeys.v38103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34828, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove50), (EN.Certificate.SharedKeys.v35337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35388, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove122), (EN.Certificate.SharedKeys.v36085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v38603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39429, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v38605, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove58), (EN.Certificate.SharedKeys.v39431, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v39598, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove123), (EN.Certificate.SharedKeys.v40831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-303567) 67108864, #[(⟨6, 1789, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09343, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v18906, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove66), (EN.Certificate.SharedKeys.v19797, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove35), (EN.Certificate.SharedKeys.v20986, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26696, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27174, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v31072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31233, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26705, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove70), (EN.Certificate.SharedKeys.v27183, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove43), (EN.Certificate.SharedKeys.v31081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31236, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v35647, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36950, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v38058, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v34988, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove74), (EN.Certificate.SharedKeys.v35337, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove51), (EN.Certificate.SharedKeys.v35951, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39338, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39429, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v40088, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39340, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove78), (EN.Certificate.SharedKeys.v39431, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove59), (EN.Certificate.SharedKeys.v40090, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40581, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40755, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1376685) 67108864, #[(⟨6, 1789, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09342, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v19349, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove124), (EN.Certificate.SharedKeys.v19839, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove120), (EN.Certificate.SharedKeys.v20986, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove67), (EN.Certificate.SharedKeys.v21065, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove37), (EN.Certificate.SharedKeys.v26892, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27232, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31233, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v26883, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove84), (EN.Certificate.SharedKeys.v27229, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove117), (EN.Certificate.SharedKeys.v31081, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove71), (EN.Certificate.SharedKeys.v31236, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove45), (EN.Certificate.SharedKeys.v36894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove125), (EN.Certificate.SharedKeys.v36980, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove121), (EN.Certificate.SharedKeys.v38058, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v35213, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove126), (EN.Certificate.SharedKeys.v35388, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove122), (EN.Certificate.SharedKeys.v35951, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove75), (EN.Certificate.SharedKeys.v36085, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove53), (EN.Certificate.SharedKeys.v39509, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40088, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v39507, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove88), (EN.Certificate.SharedKeys.v39598, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove60), (EN.Certificate.SharedKeys.v40090, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove79), (EN.Certificate.SharedKeys.v40195, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove61), (EN.Certificate.SharedKeys.v40655, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove127), (EN.Certificate.SharedKeys.v40692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove123), (EN.Certificate.SharedKeys.v40755, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-341835) 16777216, #[(⟨6, 1789, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v09341, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove33), (EN.Certificate.SharedKeys.v22561, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove90), (EN.Certificate.SharedKeys.v23060, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove38), (EN.Certificate.SharedKeys.v26696, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove68), (EN.Certificate.SharedKeys.v27174, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove39), (EN.Certificate.SharedKeys.v26892, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove83), (EN.Certificate.SharedKeys.v27232, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove116), (EN.Certificate.SharedKeys.v31072, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove69), (EN.Certificate.SharedKeys.v31233, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove41), (EN.Certificate.SharedKeys.v28934, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove91), (EN.Certificate.SharedKeys.v30619, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove46), (EN.Certificate.SharedKeys.v35647, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove72), (EN.Certificate.SharedKeys.v36950, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove47), (EN.Certificate.SharedKeys.v36894, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove125), (EN.Certificate.SharedKeys.v36980, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove121), (EN.Certificate.SharedKeys.v38058, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove73), (EN.Certificate.SharedKeys.v38103, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove49), (EN.Certificate.SharedKeys.v38504, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove92), (EN.Certificate.SharedKeys.v38603, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove54), (EN.Certificate.SharedKeys.v39338, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove76), (EN.Certificate.SharedKeys.v39429, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove55), (EN.Certificate.SharedKeys.v39509, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove87), (EN.Certificate.SharedKeys.v39600, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove56), (EN.Certificate.SharedKeys.v40088, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove77), (EN.Certificate.SharedKeys.v40193, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove57), (EN.Certificate.SharedKeys.v40408, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove93), (EN.Certificate.SharedKeys.v40463, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove62), (EN.Certificate.SharedKeys.v40581, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove80), (EN.Certificate.SharedKeys.v40622, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove63), (EN.Certificate.SharedKeys.v40655, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove127), (EN.Certificate.SharedKeys.v40692, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove123), (EN.Certificate.SharedKeys.v40755, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove81), (EN.Certificate.SharedKeys.v40831, EN.Certificate.ReplayDegreeMaskMoves.Rows11328.maskMove65)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11376
end
