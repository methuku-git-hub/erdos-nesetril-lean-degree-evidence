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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P071

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1985651) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00709, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove0), (EN.Certificate.SharedKeys.v02334, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove1), (EN.Certificate.SharedKeys.v03301, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v03399, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove3), (EN.Certificate.SharedKeys.v03661, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (EN.Certificate.SharedKeys.v03449, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (EN.Certificate.SharedKeys.v03680, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03733, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (EN.Certificate.SharedKeys.v03775, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1985651) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1127715) 33554432, #[(⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00707, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02411, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove10), (EN.Certificate.SharedKeys.v03367, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03449, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (EN.Certificate.SharedKeys.v03680, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03449, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (EN.Certificate.SharedKeys.v03680, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (EN.Certificate.SharedKeys.v03733, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (EN.Certificate.SharedKeys.v03775, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2075575) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02294, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v11993, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove15), (EN.Certificate.SharedKeys.v12477, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13035, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove17), (EN.Certificate.SharedKeys.v13196, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13035, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove19), (EN.Certificate.SharedKeys.v13196, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v13834, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13063, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove23), (EN.Certificate.SharedKeys.v13241, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v13840, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v13840, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14334, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (354263) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02304, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v04648, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove31), (EN.Certificate.SharedKeys.v06818, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v06818, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (EN.Certificate.SharedKeys.v09365, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v06863, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12241, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v12477, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13196, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13196, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v14110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13241, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v14116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-270569) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02299, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove39), (EN.Certificate.SharedKeys.v05889, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove40), (EN.Certificate.SharedKeys.v06818, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v08916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (EN.Certificate.SharedKeys.v09365, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v08922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v12144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12241, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13035, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove17), (EN.Certificate.SharedKeys.v13196, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13834, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14110, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13840, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14334, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-270569) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (126181) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02296, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v05913, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove44), (EN.Certificate.SharedKeys.v06863, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (EN.Certificate.SharedKeys.v08922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v08922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove45), (EN.Certificate.SharedKeys.v09370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12241, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13063, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove23), (EN.Certificate.SharedKeys.v13241, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v13840, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v13840, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14334, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6178393) 67108864, #[(⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11993, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21567, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove47), (EN.Certificate.SharedKeys.v23233, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v23265, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v30916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v23265, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (EN.Certificate.SharedKeys.v30916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v31004, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v37898, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v23277, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (EN.Certificate.SharedKeys.v30922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v31007, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v37900, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v31007, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v37900, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v38025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43673, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v43744, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v43829, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v43855, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove65), (EN.Certificate.SharedKeys.v43909, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v43855, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove67), (EN.Certificate.SharedKeys.v43909, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v43960, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v44021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v43858, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove71), (EN.Certificate.SharedKeys.v43913, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44079, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44143, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (696393) 33554432, #[(⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375777, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11992, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21673, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove79), (EN.Certificate.SharedKeys.v23233, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v25088, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v25088, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (EN.Certificate.SharedKeys.v30916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v34751, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37898, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v25102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (EN.Certificate.SharedKeys.v30922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37900, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37900, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v43652, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43673, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v23575, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43829, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v32419, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43909, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v32419, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43909, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38611, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v32428, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43913, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44090, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44143, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-14211) 2097152, #[(⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11991, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove95), (EN.Certificate.SharedKeys.v21963, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove96), (EN.Certificate.SharedKeys.v23265, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v25088, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v28111, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (EN.Certificate.SharedKeys.v31004, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v34751, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37898, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v28116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (EN.Certificate.SharedKeys.v31007, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37900, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v37869, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (EN.Certificate.SharedKeys.v38025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43652, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43673, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31636, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove100), (EN.Certificate.SharedKeys.v43855, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove65), (EN.Certificate.SharedKeys.v32419, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43909, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v38354, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43960, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38611, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v38355, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v44034, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44079, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44090, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44143, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-14211) 2097152, #[(⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (32677) 8388608, #[(⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11990, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21986, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove104), (EN.Certificate.SharedKeys.v23277, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (EN.Certificate.SharedKeys.v25102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (EN.Certificate.SharedKeys.v30922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v28116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (EN.Certificate.SharedKeys.v31007, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37900, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v28116, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove105), (EN.Certificate.SharedKeys.v31007, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v34753, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37900, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v37869, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (EN.Certificate.SharedKeys.v38025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43652, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43673, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31640, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove106), (EN.Certificate.SharedKeys.v43858, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove71), (EN.Certificate.SharedKeys.v32428, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43913, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38355, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38355, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44034, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44079, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44090, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44143, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5718815) 33554432, #[(⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11989, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v23209, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove108), (EN.Certificate.SharedKeys.v43744, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v23575, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43829, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v31636, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove100), (EN.Certificate.SharedKeys.v43855, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove65), (EN.Certificate.SharedKeys.v32419, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43909, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v31636, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove109), (EN.Certificate.SharedKeys.v43855, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove67), (EN.Certificate.SharedKeys.v32419, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43909, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38354, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43960, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38611, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v31640, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove106), (EN.Certificate.SharedKeys.v43858, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove71), (EN.Certificate.SharedKeys.v32428, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43913, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38355, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38355, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43961, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38613, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44034, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44079, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44090, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44143, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2495453) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00700, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02339, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove110), (EN.Certificate.SharedKeys.v03296, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (EN.Certificate.SharedKeys.v03403, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove3), (EN.Certificate.SharedKeys.v03657, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (EN.Certificate.SharedKeys.v03458, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (EN.Certificate.SharedKeys.v03675, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (EN.Certificate.SharedKeys.v03740, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (EN.Certificate.SharedKeys.v03771, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-714949) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00709, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02298, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v03292, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v03296, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (EN.Certificate.SharedKeys.v03657, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (EN.Certificate.SharedKeys.v03359, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03668, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03675, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (EN.Certificate.SharedKeys.v03771, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-660113) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00703, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02330, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove1), (EN.Certificate.SharedKeys.v03292, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v03403, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove3), (EN.Certificate.SharedKeys.v03657, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (EN.Certificate.SharedKeys.v03446, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (EN.Certificate.SharedKeys.v03668, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03740, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (EN.Certificate.SharedKeys.v03771, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2847295) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00698, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02407, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove10), (EN.Certificate.SharedKeys.v03359, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03446, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (EN.Certificate.SharedKeys.v03668, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03458, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (EN.Certificate.SharedKeys.v03675, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (EN.Certificate.SharedKeys.v03740, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (EN.Certificate.SharedKeys.v03771, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1106493) 67108864, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02326, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v12000, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove15), (EN.Certificate.SharedKeys.v12487, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove112), (EN.Certificate.SharedKeys.v13221, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13090, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove19), (EN.Certificate.SharedKeys.v13268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v13875, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14151, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13099, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove23), (EN.Certificate.SharedKeys.v13282, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v13882, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14158, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v13927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14362, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14454, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (74639) 16777216, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02340, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v04659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove31), (EN.Certificate.SharedKeys.v06837, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v06883, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (EN.Certificate.SharedKeys.v09383, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v06904, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (EN.Certificate.SharedKeys.v09389, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v09426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12251, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v12487, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13221, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v14151, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13282, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v14158, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14454, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-48199) 8388608, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02335, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v05890, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove113), (EN.Certificate.SharedKeys.v06837, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v08936, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (EN.Certificate.SharedKeys.v09383, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v08943, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (EN.Certificate.SharedKeys.v09389, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v12156, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12251, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove112), (EN.Certificate.SharedKeys.v13221, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13875, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14151, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13882, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14158, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14362, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14454, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-42695) 8388608, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02331, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v05926, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove114), (EN.Certificate.SharedKeys.v06883, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (EN.Certificate.SharedKeys.v08936, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (EN.Certificate.SharedKeys.v09383, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v08989, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove45), (EN.Certificate.SharedKeys.v09426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12156, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12251, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13090, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove19), (EN.Certificate.SharedKeys.v13268, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v13875, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14151, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14362, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14454, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-356961) 67108864, #[(⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02328, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v05942, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove44), (EN.Certificate.SharedKeys.v06904, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (EN.Certificate.SharedKeys.v08943, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (EN.Certificate.SharedKeys.v09389, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v08989, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove45), (EN.Certificate.SharedKeys.v09426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12156, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12251, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13099, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove23), (EN.Certificate.SharedKeys.v13282, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v13882, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14158, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v13927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14203, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14362, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14454, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-68427) 4194304, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12000, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21568, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove47), (EN.Certificate.SharedKeys.v23235, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v23263, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v30918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v23270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (EN.Certificate.SharedKeys.v30924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v30997, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v37901, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v23278, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (EN.Certificate.SharedKeys.v30927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v31002, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v37903, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v31012, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v37914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v38021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43676, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v43745, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v43830, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v43855, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v43910, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v43859, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (EN.Certificate.SharedKeys.v43914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v43962, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v43861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove71), (EN.Certificate.SharedKeys.v43916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v43963, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v44024, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v43967, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44080, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (77835) 16777216, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11999, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21676, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove79), (EN.Certificate.SharedKeys.v23235, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v25090, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v25104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (EN.Certificate.SharedKeys.v30924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v34754, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37901, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v25108, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (EN.Certificate.SharedKeys.v30927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v34755, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37903, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v34766, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v43653, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43676, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v23578, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43830, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v32424, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43910, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v32433, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v32436, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38619, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44024, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38636, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (652375) 67108864, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11998, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21959, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove96), (EN.Certificate.SharedKeys.v23263, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v25090, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30918, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v28102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (EN.Certificate.SharedKeys.v30997, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v34754, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37901, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v28109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (EN.Certificate.SharedKeys.v31002, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v34755, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37903, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v37863, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (EN.Certificate.SharedKeys.v38021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43653, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43676, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31636, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (EN.Certificate.SharedKeys.v43855, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v32424, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43910, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v38359, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43962, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v38361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43963, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38619, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44024, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v44040, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44080, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-60295) 16777216, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11997, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove118), (EN.Certificate.SharedKeys.v23270, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (EN.Certificate.SharedKeys.v25104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (EN.Certificate.SharedKeys.v30924, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v28102, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (EN.Certificate.SharedKeys.v30997, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v34754, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37901, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v28123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove105), (EN.Certificate.SharedKeys.v31012, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v34766, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v37863, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (EN.Certificate.SharedKeys.v38021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43653, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43676, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31642, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove109), (EN.Certificate.SharedKeys.v43859, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (EN.Certificate.SharedKeys.v32433, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38359, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43962, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v38370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43967, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38636, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44040, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44080, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (90851) 16777216, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11996, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21987, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove104), (EN.Certificate.SharedKeys.v23278, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (EN.Certificate.SharedKeys.v25108, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (EN.Certificate.SharedKeys.v30927, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v28109, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (EN.Certificate.SharedKeys.v31002, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v34755, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37903, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v28123, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove105), (EN.Certificate.SharedKeys.v31012, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v34766, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v37863, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (EN.Certificate.SharedKeys.v38021, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43653, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43676, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31645, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove106), (EN.Certificate.SharedKeys.v43861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove71), (EN.Certificate.SharedKeys.v32436, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43963, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38619, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44024, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43967, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38636, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44040, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44080, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-42969) 4194304, #[(⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v11995, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v23211, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove108), (EN.Certificate.SharedKeys.v43745, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v23578, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43830, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v31636, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (EN.Certificate.SharedKeys.v43855, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v32424, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43910, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v31642, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove109), (EN.Certificate.SharedKeys.v43859, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (EN.Certificate.SharedKeys.v32433, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43914, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38359, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43962, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38617, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44023, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v31645, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove106), (EN.Certificate.SharedKeys.v43861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove71), (EN.Certificate.SharedKeys.v32436, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43916, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38361, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43963, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38619, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44024, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38370, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43967, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38636, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44028, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44040, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44080, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44096, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44144, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2362449) 16777216, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00719, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02356, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove119), (EN.Certificate.SharedKeys.v03416, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03416, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (EN.Certificate.SharedKeys.v03692, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03330, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (EN.Certificate.SharedKeys.v03696, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove120), (EN.Certificate.SharedKeys.v03696, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove121), (EN.Certificate.SharedKeys.v03782, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1108635) 4194304, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00721, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02352, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove122), (EN.Certificate.SharedKeys.v03412, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (EN.Certificate.SharedKeys.v03412, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove3), (EN.Certificate.SharedKeys.v03689, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (EN.Certificate.SharedKeys.v03330, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (EN.Certificate.SharedKeys.v03696, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove120), (EN.Certificate.SharedKeys.v03696, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove121), (EN.Certificate.SharedKeys.v03782, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (150831) 8388608, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00723, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove123), (EN.Certificate.SharedKeys.v02348, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v03326, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v03412, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (EN.Certificate.SharedKeys.v03689, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (EN.Certificate.SharedKeys.v03416, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03692, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03696, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove120), (EN.Certificate.SharedKeys.v03782, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (150831) 8388608, #[(⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00723, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove123), (EN.Certificate.SharedKeys.v02348, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v03326, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v03412, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (EN.Certificate.SharedKeys.v03689, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove4), (EN.Certificate.SharedKeys.v03416, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03692, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03696, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove120), (EN.Certificate.SharedKeys.v03782, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1361343) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02347, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v12006, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove15), (EN.Certificate.SharedKeys.v12493, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13052, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove17), (EN.Certificate.SharedKeys.v13228, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13095, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove19), (EN.Certificate.SharedKeys.v13275, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v13889, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13095, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove23), (EN.Certificate.SharedKeys.v13275, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v13889, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v13921, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14197, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14369, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14461, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1292089) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02357, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v04665, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove31), (EN.Certificate.SharedKeys.v06850, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v06890, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (EN.Certificate.SharedKeys.v09396, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v06890, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (EN.Certificate.SharedKeys.v09396, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v09420, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12257, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v12493, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13228, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13275, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v14165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13275, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v14165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14197, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14461, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (199233) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02353, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v05902, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove40), (EN.Certificate.SharedKeys.v06850, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v08957, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (EN.Certificate.SharedKeys.v09396, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v08957, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (EN.Certificate.SharedKeys.v09396, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v12169, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12257, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13052, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove17), (EN.Certificate.SharedKeys.v13228, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13889, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13889, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14369, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14461, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-470145) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02349, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove124), (EN.Certificate.SharedKeys.v05931, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove114), (EN.Certificate.SharedKeys.v06890, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (EN.Certificate.SharedKeys.v08957, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (EN.Certificate.SharedKeys.v09396, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v08983, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove45), (EN.Certificate.SharedKeys.v09420, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12169, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12257, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13095, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove19), (EN.Certificate.SharedKeys.v13275, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v13889, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14165, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13921, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14197, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14369, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14461, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-470145) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1713183) 67108864, #[(⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12006, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21569, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove47), (EN.Certificate.SharedKeys.v23236, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v23266, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v30920, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v23271, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove125), (EN.Certificate.SharedKeys.v30925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v31005, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v37905, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v23271, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove126), (EN.Certificate.SharedKeys.v30925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v31005, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v37905, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v31000, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v37912, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v38022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove127), (EN.Certificate.SharedKeys.v43677, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v43746, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v43831, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v43856, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v43911, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v43860, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove128), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v43860, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove129), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v43966, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v44027, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44081, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44145, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (281931) 33554432, #[(⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12005, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21677, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove79), (EN.Certificate.SharedKeys.v23236, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v25093, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30920, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v25105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (EN.Certificate.SharedKeys.v30925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v34756, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37905, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v25105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (EN.Certificate.SharedKeys.v30925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v34756, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37905, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v34765, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37912, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v43654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43677, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v23579, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43831, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v32426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43911, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v32434, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v32434, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38634, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44027, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44097, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44145, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-59603) 8388608, #[(⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12004, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21964, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove96), (EN.Certificate.SharedKeys.v23266, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v25093, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30920, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v28112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (EN.Certificate.SharedKeys.v31005, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v34756, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37905, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v28112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (EN.Certificate.SharedKeys.v31005, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v34756, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37905, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v37865, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove130), (EN.Certificate.SharedKeys.v38022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove127), (EN.Certificate.SharedKeys.v43654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43677, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31638, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove100), (EN.Certificate.SharedKeys.v43856, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v32426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43911, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v44041, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44081, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44097, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44145, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-65857) 8388608, #[(⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12003, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove131), (EN.Certificate.SharedKeys.v21971, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove132), (EN.Certificate.SharedKeys.v23271, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove125), (EN.Certificate.SharedKeys.v25105, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (EN.Certificate.SharedKeys.v30925, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v28112, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (EN.Certificate.SharedKeys.v31005, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v34756, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37905, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v28107, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove105), (EN.Certificate.SharedKeys.v31000, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v34765, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37912, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v37865, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove130), (EN.Certificate.SharedKeys.v38022, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove127), (EN.Certificate.SharedKeys.v43654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43677, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31643, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove109), (EN.Certificate.SharedKeys.v43860, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove128), (EN.Certificate.SharedKeys.v32434, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v38368, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43966, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38634, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44027, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44041, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44081, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44097, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44145, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-65857) 8388608, #[(⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-403497) 8388608, #[(⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12002, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v23212, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove108), (EN.Certificate.SharedKeys.v43746, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v23579, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43831, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v31638, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove100), (EN.Certificate.SharedKeys.v43856, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v32426, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43911, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v31643, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove109), (EN.Certificate.SharedKeys.v43860, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove128), (EN.Certificate.SharedKeys.v32434, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v31643, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove106), (EN.Certificate.SharedKeys.v43860, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove129), (EN.Certificate.SharedKeys.v32434, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38363, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43964, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38621, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44025, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38368, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43966, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38634, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44027, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44041, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove103), (EN.Certificate.SharedKeys.v44081, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44097, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove94), (EN.Certificate.SharedKeys.v44145, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5309689) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00679, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02399, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove10), (EN.Certificate.SharedKeys.v03345, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03345, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (EN.Certificate.SharedKeys.v03645, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03515, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (EN.Certificate.SharedKeys.v03708, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (EN.Certificate.SharedKeys.v03708, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (EN.Certificate.SharedKeys.v03760, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove133)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-87411) 33554432, #[(⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00684, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove123), (EN.Certificate.SharedKeys.v02279, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v03277, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v03338, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (EN.Certificate.SharedKeys.v03642, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove134), (EN.Certificate.SharedKeys.v03345, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03645, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03708, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (EN.Certificate.SharedKeys.v03760, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove133)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-87411) 33554432, #[(⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3968169) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00681, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02391, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove110), (EN.Certificate.SharedKeys.v03338, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (EN.Certificate.SharedKeys.v03338, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove3), (EN.Certificate.SharedKeys.v03642, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove134), (EN.Certificate.SharedKeys.v03515, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (EN.Certificate.SharedKeys.v03708, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (EN.Certificate.SharedKeys.v03708, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (EN.Certificate.SharedKeys.v03760, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove133)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-377913) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02390, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v12012, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove15), (EN.Certificate.SharedKeys.v12507, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13060, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove112), (EN.Certificate.SharedKeys.v13364, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13060, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove135), (EN.Certificate.SharedKeys.v13364, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v14026, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13136, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove23), (EN.Certificate.SharedKeys.v13384, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v14039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14390, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14482, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-714663) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02400, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v04685, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove31), (EN.Certificate.SharedKeys.v06967, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v06967, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove33), (EN.Certificate.SharedKeys.v09457, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v07006, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (EN.Certificate.SharedKeys.v09469, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v09469, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v12507, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13364, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13364, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13384, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14482, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (194631) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02395, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove39), (EN.Certificate.SharedKeys.v05907, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove113), (EN.Certificate.SharedKeys.v06967, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove32), (EN.Certificate.SharedKeys.v09029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove41), (EN.Certificate.SharedKeys.v09457, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove34), (EN.Certificate.SharedKeys.v09049, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (EN.Certificate.SharedKeys.v09469, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v12199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13060, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove112), (EN.Certificate.SharedKeys.v13364, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v14026, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14302, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v14039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14390, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14482, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (194631) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-571453) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02392, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v05965, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove44), (EN.Certificate.SharedKeys.v07006, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove35), (EN.Certificate.SharedKeys.v09049, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove42), (EN.Certificate.SharedKeys.v09469, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove36), (EN.Certificate.SharedKeys.v09049, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove45), (EN.Certificate.SharedKeys.v09469, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove37), (EN.Certificate.SharedKeys.v12199, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove43), (EN.Certificate.SharedKeys.v12272, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove38), (EN.Certificate.SharedKeys.v13136, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove23), (EN.Certificate.SharedKeys.v13384, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v14039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14039, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14315, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14390, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14482, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1558665) 67108864, #[(⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113656, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12012, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21570, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove47), (EN.Certificate.SharedKeys.v23239, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v23267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v30932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v23267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove51), (EN.Certificate.SharedKeys.v30932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v30996, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v23279, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (EN.Certificate.SharedKeys.v30938, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v31008, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v31008, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v38019, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43678, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v43747, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v43832, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v43968, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v44029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v43862, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove136), (EN.Certificate.SharedKeys.v43920, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44082, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-586595) 33554432, #[(⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375777, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375934, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12011, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21683, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove79), (EN.Certificate.SharedKeys.v23239, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove48), (EN.Certificate.SharedKeys.v25114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v25114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove81), (EN.Certificate.SharedKeys.v30932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove52), (EN.Certificate.SharedKeys.v34769, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v25124, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (EN.Certificate.SharedKeys.v30938, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v34772, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v34772, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v43655, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43678, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v23588, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43832, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v32459, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v32459, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v32465, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43920, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-14107) 4194304, #[(⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12010, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove95), (EN.Certificate.SharedKeys.v21965, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove96), (EN.Certificate.SharedKeys.v23267, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove49), (EN.Certificate.SharedKeys.v25114, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove80), (EN.Certificate.SharedKeys.v30932, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove50), (EN.Certificate.SharedKeys.v28101, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove97), (EN.Certificate.SharedKeys.v30996, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove53), (EN.Certificate.SharedKeys.v34769, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove82), (EN.Certificate.SharedKeys.v37915, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove54), (EN.Certificate.SharedKeys.v28117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (EN.Certificate.SharedKeys.v31008, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v34772, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v37861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (EN.Certificate.SharedKeys.v38019, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43655, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43678, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31639, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v32459, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v38386, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43968, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v44048, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove138), (EN.Certificate.SharedKeys.v44082, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-14107) 4194304, #[(⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375932, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-199969) 67108864, #[(⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58999, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113656, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375777, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375779, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12009, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v21988, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove104), (EN.Certificate.SharedKeys.v23279, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove55), (EN.Certificate.SharedKeys.v25124, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove83), (EN.Certificate.SharedKeys.v30938, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove56), (EN.Certificate.SharedKeys.v28117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove98), (EN.Certificate.SharedKeys.v31008, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove57), (EN.Certificate.SharedKeys.v34772, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove84), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove58), (EN.Certificate.SharedKeys.v28117, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove105), (EN.Certificate.SharedKeys.v31008, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove59), (EN.Certificate.SharedKeys.v34772, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove85), (EN.Certificate.SharedKeys.v37922, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove60), (EN.Certificate.SharedKeys.v37861, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove99), (EN.Certificate.SharedKeys.v38019, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove61), (EN.Certificate.SharedKeys.v43655, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove86), (EN.Certificate.SharedKeys.v43678, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove62), (EN.Certificate.SharedKeys.v31649, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove106), (EN.Certificate.SharedKeys.v43862, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove136), (EN.Certificate.SharedKeys.v32465, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43920, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44048, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove138), (EN.Certificate.SharedKeys.v44082, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-288379) 33554432, #[(⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39920, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375843, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375907, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375911, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375917, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375909, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375917, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375932, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375933, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v12008, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove46), (EN.Certificate.SharedKeys.v23215, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove108), (EN.Certificate.SharedKeys.v43747, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove63), (EN.Certificate.SharedKeys.v23588, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove87), (EN.Certificate.SharedKeys.v43832, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove64), (EN.Certificate.SharedKeys.v31639, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove117), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove115), (EN.Certificate.SharedKeys.v32459, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove88), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove66), (EN.Certificate.SharedKeys.v31639, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove139), (EN.Certificate.SharedKeys.v43857, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove116), (EN.Certificate.SharedKeys.v32459, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove89), (EN.Certificate.SharedKeys.v43917, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove68), (EN.Certificate.SharedKeys.v38386, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove101), (EN.Certificate.SharedKeys.v43968, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove69), (EN.Certificate.SharedKeys.v38652, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove90), (EN.Certificate.SharedKeys.v44029, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove70), (EN.Certificate.SharedKeys.v31649, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove106), (EN.Certificate.SharedKeys.v43862, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove136), (EN.Certificate.SharedKeys.v32465, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove91), (EN.Certificate.SharedKeys.v43920, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove72), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove102), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove73), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove92), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove74), (EN.Certificate.SharedKeys.v38393, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove107), (EN.Certificate.SharedKeys.v43970, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove75), (EN.Certificate.SharedKeys.v38659, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove93), (EN.Certificate.SharedKeys.v44031, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove76), (EN.Certificate.SharedKeys.v44048, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove138), (EN.Certificate.SharedKeys.v44082, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove77), (EN.Certificate.SharedKeys.v44104, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove137), (EN.Certificate.SharedKeys.v44146, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2004139) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 191, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00695, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02415, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove10), (EN.Certificate.SharedKeys.v03363, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03453, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (EN.Certificate.SharedKeys.v03671, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03453, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove12), (EN.Certificate.SharedKeys.v03671, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (EN.Certificate.SharedKeys.v03736, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (EN.Certificate.SharedKeys.v03768, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove133)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1188133) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00707, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove9), (EN.Certificate.SharedKeys.v02295, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v03289, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v03289, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove111), (EN.Certificate.SharedKeys.v03654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove134), (EN.Certificate.SharedKeys.v03363, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove11), (EN.Certificate.SharedKeys.v03671, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03671, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove13), (EN.Certificate.SharedKeys.v03768, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove133)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1288977) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00698, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove0), (EN.Certificate.SharedKeys.v02327, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove1), (EN.Certificate.SharedKeys.v03289, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove2), (EN.Certificate.SharedKeys.v03396, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove3), (EN.Certificate.SharedKeys.v03654, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove134), (EN.Certificate.SharedKeys.v03453, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove5), (EN.Certificate.SharedKeys.v03671, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove6), (EN.Certificate.SharedKeys.v03736, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove7), (EN.Certificate.SharedKeys.v03768, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove133)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1288977) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-247083) 2097152, #[(⟨5, 191, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 5873, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02406, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove14), (EN.Certificate.SharedKeys.v12018, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove15), (EN.Certificate.SharedKeys.v12512, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove16), (EN.Certificate.SharedKeys.v13066, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove112), (EN.Certificate.SharedKeys.v13371, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove18), (EN.Certificate.SharedKeys.v13103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove135), (EN.Certificate.SharedKeys.v13377, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove20), (EN.Certificate.SharedKeys.v14032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove21), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove22), (EN.Certificate.SharedKeys.v13103, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove140), (EN.Certificate.SharedKeys.v13377, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove24), (EN.Certificate.SharedKeys.v14032, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove25), (EN.Certificate.SharedKeys.v14308, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove26), (EN.Certificate.SharedKeys.v14046, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove27), (EN.Certificate.SharedKeys.v14322, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove28), (EN.Certificate.SharedKeys.v14395, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove29), (EN.Certificate.SharedKeys.v14487, EN.Certificate.ReplayDegreeMaskMoves.Rows14016.maskMove30)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14064
end
