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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08832
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import ENReplay.Keys.P010
public import ENReplay.Keys.P016
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P057

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-274537) 16777216, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01718, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove0), (EN.Certificate.SharedKeys.v04368, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove1), (EN.Certificate.SharedKeys.v04454, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove2), (EN.Certificate.SharedKeys.v07829, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove3), (EN.Certificate.SharedKeys.v08079, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (EN.Certificate.SharedKeys.v07829, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove5), (EN.Certificate.SharedKeys.v08079, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove6), (EN.Certificate.SharedKeys.v11204, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove7), (EN.Certificate.SharedKeys.v11533, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (EN.Certificate.SharedKeys.v07851, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove9), (EN.Certificate.SharedKeys.v08115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (EN.Certificate.SharedKeys.v11211, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (EN.Certificate.SharedKeys.v11540, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v11211, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove13), (EN.Certificate.SharedKeys.v11540, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove14), (EN.Certificate.SharedKeys.v11828, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove15), (EN.Certificate.SharedKeys.v11889, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5027159) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01712, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove0), (EN.Certificate.SharedKeys.v07448, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove17), (EN.Certificate.SharedKeys.v07791, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove18), (EN.Certificate.SharedKeys.v07851, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove9), (EN.Certificate.SharedKeys.v08115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (EN.Certificate.SharedKeys.v10941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove19), (EN.Certificate.SharedKeys.v11130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11211, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (EN.Certificate.SharedKeys.v11540, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v10941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove21), (EN.Certificate.SharedKeys.v11130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (EN.Certificate.SharedKeys.v11211, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove13), (EN.Certificate.SharedKeys.v11540, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove14), (EN.Certificate.SharedKeys.v11765, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove23), (EN.Certificate.SharedKeys.v11794, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11828, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove15), (EN.Certificate.SharedKeys.v11889, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-355935) 16777216, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01714, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove25), (EN.Certificate.SharedKeys.v07414, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove26), (EN.Certificate.SharedKeys.v07724, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (EN.Certificate.SharedKeys.v07829, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove3), (EN.Certificate.SharedKeys.v08079, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (EN.Certificate.SharedKeys.v10934, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove28), (EN.Certificate.SharedKeys.v11123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (EN.Certificate.SharedKeys.v11204, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove7), (EN.Certificate.SharedKeys.v11533, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (EN.Certificate.SharedKeys.v10941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove19), (EN.Certificate.SharedKeys.v11130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11211, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (EN.Certificate.SharedKeys.v11540, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v11765, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove23), (EN.Certificate.SharedKeys.v11794, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11828, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove15), (EN.Certificate.SharedKeys.v11889, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-355935) 16777216, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-133044601628909658609240113865887585) 3464093583436479746717222888892530688, #[(⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07450, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v17063, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (EN.Certificate.SharedKeys.v17522, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (EN.Certificate.SharedKeys.v19009, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v20377, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v20219, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20665, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23705, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23923, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v24767, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v25320, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v26141, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v28940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29719, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33854, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v24767, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (EN.Certificate.SharedKeys.v25320, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (EN.Certificate.SharedKeys.v26141, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v28940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v29719, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33854, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v30506, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v35153, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v30651, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v35666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35714, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35752, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35813, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35858, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5355707) 67108864, #[(⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07449, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v17077, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove63), (EN.Certificate.SharedKeys.v17522, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (EN.Certificate.SharedKeys.v19016, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (EN.Certificate.SharedKeys.v20377, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v20230, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (EN.Certificate.SharedKeys.v20665, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23718, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23923, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v24792, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (EN.Certificate.SharedKeys.v25320, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v26157, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33854, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v24792, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove71), (EN.Certificate.SharedKeys.v25320, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (EN.Certificate.SharedKeys.v26157, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (EN.Certificate.SharedKeys.v28940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v29740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (EN.Certificate.SharedKeys.v29925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33854, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v30516, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (EN.Certificate.SharedKeys.v35153, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v30656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35723, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35752, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35822, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35858, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1338053246417253695019673870671) 20282409603651670423947251286016, #[(⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07448, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v17676, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove79), (EN.Certificate.SharedKeys.v19009, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v19016, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (EN.Certificate.SharedKeys.v20377, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v23618, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23705, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23718, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23923, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v19219, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26141, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26157, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v33096, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33854, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v19219, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (EN.Certificate.SharedKeys.v26141, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v26157, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (EN.Certificate.SharedKeys.v28940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v33096, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33854, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v20891, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30651, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35772, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (EN.Certificate.SharedKeys.v35813, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35822, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35858, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (916911465760634389509425464170474847) 13856374333745918986868891555570122752, #[(⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07447, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v20005, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove87), (EN.Certificate.SharedKeys.v20219, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20230, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (EN.Certificate.SharedKeys.v20665, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23618, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23705, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23718, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23923, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v29662, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29719, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33096, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33854, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v29662, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (EN.Certificate.SharedKeys.v29719, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (EN.Certificate.SharedKeys.v29925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33096, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33854, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v35682, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove90), (EN.Certificate.SharedKeys.v35714, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35723, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35752, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35772, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (EN.Certificate.SharedKeys.v35813, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35822, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35858, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07445 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-304531120328467769176710747543787405) 13856374333745918986868891555570122752, #[(⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07446, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove91), (EN.Certificate.SharedKeys.v18835, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove92), (EN.Certificate.SharedKeys.v24767, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v24792, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (EN.Certificate.SharedKeys.v25320, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v19219, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26141, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26157, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29662, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29719, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33096, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33183, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33207, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33854, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v20818, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (EN.Certificate.SharedKeys.v30506, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v30516, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (EN.Certificate.SharedKeys.v35153, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v20891, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30651, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35682, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove90), (EN.Certificate.SharedKeys.v35714, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35723, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35752, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35772, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (EN.Certificate.SharedKeys.v35813, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35822, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35858, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1474901) 67108864, #[(⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-439121) 67108864, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01734, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove94), (EN.Certificate.SharedKeys.v04338, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove95), (EN.Certificate.SharedKeys.v04459, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove2), (EN.Certificate.SharedKeys.v07731, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (EN.Certificate.SharedKeys.v08086, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (EN.Certificate.SharedKeys.v07802, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove96), (EN.Certificate.SharedKeys.v08119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove6), (EN.Certificate.SharedKeys.v11136, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (EN.Certificate.SharedKeys.v11546, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (EN.Certificate.SharedKeys.v07805, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove18), (EN.Certificate.SharedKeys.v08121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (EN.Certificate.SharedKeys.v11137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11547, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v11185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (EN.Certificate.SharedKeys.v11585, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove14), (EN.Certificate.SharedKeys.v11810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11895, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-439121) 67108864, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-96317) 8388608, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove0), (EN.Certificate.SharedKeys.v07455, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove17), (EN.Certificate.SharedKeys.v07805, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove18), (EN.Certificate.SharedKeys.v07805, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove9), (EN.Certificate.SharedKeys.v08121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (EN.Certificate.SharedKeys.v10937, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove97), (EN.Certificate.SharedKeys.v11137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (EN.Certificate.SharedKeys.v11547, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v10964, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove21), (EN.Certificate.SharedKeys.v11185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (EN.Certificate.SharedKeys.v11185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove13), (EN.Certificate.SharedKeys.v11585, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove14), (EN.Certificate.SharedKeys.v11767, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove98), (EN.Certificate.SharedKeys.v11810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove15), (EN.Certificate.SharedKeys.v11895, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (975) 1048576, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01731, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove0), (EN.Certificate.SharedKeys.v07421, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove26), (EN.Certificate.SharedKeys.v07731, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (EN.Certificate.SharedKeys.v07731, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove3), (EN.Certificate.SharedKeys.v08086, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (EN.Certificate.SharedKeys.v10936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove99), (EN.Certificate.SharedKeys.v11136, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (EN.Certificate.SharedKeys.v11136, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove7), (EN.Certificate.SharedKeys.v11546, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (EN.Certificate.SharedKeys.v10937, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove97), (EN.Certificate.SharedKeys.v11137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (EN.Certificate.SharedKeys.v11547, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v11767, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove98), (EN.Certificate.SharedKeys.v11810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove15), (EN.Certificate.SharedKeys.v11895, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01727 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-34271) 33554432, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove0), (EN.Certificate.SharedKeys.v07452, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove100), (EN.Certificate.SharedKeys.v07802, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove96), (EN.Certificate.SharedKeys.v07802, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove5), (EN.Certificate.SharedKeys.v08119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove6), (EN.Certificate.SharedKeys.v10936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove99), (EN.Certificate.SharedKeys.v11136, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (EN.Certificate.SharedKeys.v11136, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove7), (EN.Certificate.SharedKeys.v11546, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (EN.Certificate.SharedKeys.v10964, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove21), (EN.Certificate.SharedKeys.v11185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (EN.Certificate.SharedKeys.v11185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove13), (EN.Certificate.SharedKeys.v11585, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove14), (EN.Certificate.SharedKeys.v11767, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove98), (EN.Certificate.SharedKeys.v11810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove15), (EN.Certificate.SharedKeys.v11895, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-12295301094589135140777488166923089) 659827349225996142231851978836672512, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07456, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove101), (EN.Certificate.SharedKeys.v17066, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (EN.Certificate.SharedKeys.v17523, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (EN.Certificate.SharedKeys.v19011, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v20378, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v20221, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23924, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v24769, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v25321, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v26143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v28941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29721, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29926, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33855, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v24783, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (EN.Certificate.SharedKeys.v25327, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (EN.Certificate.SharedKeys.v26150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v28947, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v29729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29932, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33862, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v30505, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v35154, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v30650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v35667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35716, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35859, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-312629) 16777216, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07456, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove101), (EN.Certificate.SharedKeys.v17066, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (EN.Certificate.SharedKeys.v17523, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (EN.Certificate.SharedKeys.v19011, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v20378, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v20221, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23924, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v24769, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v25321, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v26143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v28941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29721, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29926, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33855, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v24783, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (EN.Certificate.SharedKeys.v25327, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (EN.Certificate.SharedKeys.v26150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v28947, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v29729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29932, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33862, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v30505, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v35154, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v30650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v35667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35716, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35859, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (71649930399741623337451818187) 20282409603651670423947251286016, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7926, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07455, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v17677, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove79), (EN.Certificate.SharedKeys.v19011, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v19011, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (EN.Certificate.SharedKeys.v20378, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v23619, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23924, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v19217, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v33097, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33855, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v19224, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (EN.Certificate.SharedKeys.v26150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v26150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (EN.Certificate.SharedKeys.v28947, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v33104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33862, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v20890, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35772, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35859, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-24620646641631636364329726854411401) 659827349225996142231851978836672512, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07454, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v20006, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove87), (EN.Certificate.SharedKeys.v20221, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20221, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (EN.Certificate.SharedKeys.v20666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23619, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23924, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v29663, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29721, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29721, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29926, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33097, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33855, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v29670, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (EN.Certificate.SharedKeys.v29729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (EN.Certificate.SharedKeys.v29932, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33862, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v35682, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (EN.Certificate.SharedKeys.v35716, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35716, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35772, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35859, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1114513) 16777216, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07453, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v18830, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove92), (EN.Certificate.SharedKeys.v24769, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v24769, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (EN.Certificate.SharedKeys.v25321, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v19217, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29663, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29721, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29721, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29926, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33097, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33185, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33855, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v20816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (EN.Certificate.SharedKeys.v30505, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v30505, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (EN.Certificate.SharedKeys.v35154, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v20890, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35682, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (EN.Certificate.SharedKeys.v35716, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35716, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35772, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35859, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07451 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3794645) 67108864, #[(⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07452, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v18841, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove104), (EN.Certificate.SharedKeys.v24783, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (EN.Certificate.SharedKeys.v24783, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove71), (EN.Certificate.SharedKeys.v25327, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (EN.Certificate.SharedKeys.v19224, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (EN.Certificate.SharedKeys.v26150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v26150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (EN.Certificate.SharedKeys.v28947, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v29670, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (EN.Certificate.SharedKeys.v29729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (EN.Certificate.SharedKeys.v29932, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33194, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33862, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v20816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (EN.Certificate.SharedKeys.v30505, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v30505, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (EN.Certificate.SharedKeys.v35154, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v20890, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35682, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (EN.Certificate.SharedKeys.v35716, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35716, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35772, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35859, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (800243) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01746, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove105), (EN.Certificate.SharedKeys.v04344, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove95), (EN.Certificate.SharedKeys.v04463, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove2), (EN.Certificate.SharedKeys.v07737, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (EN.Certificate.SharedKeys.v08095, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (EN.Certificate.SharedKeys.v07795, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove96), (EN.Certificate.SharedKeys.v08095, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove106), (EN.Certificate.SharedKeys.v11143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (EN.Certificate.SharedKeys.v11552, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (EN.Certificate.SharedKeys.v07812, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove18), (EN.Certificate.SharedKeys.v08125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (EN.Certificate.SharedKeys.v11151, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11558, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v11178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (EN.Certificate.SharedKeys.v11558, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove107), (EN.Certificate.SharedKeys.v11816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (800243) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01746, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove105), (EN.Certificate.SharedKeys.v04344, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove95), (EN.Certificate.SharedKeys.v04463, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove2), (EN.Certificate.SharedKeys.v07737, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (EN.Certificate.SharedKeys.v08095, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (EN.Certificate.SharedKeys.v07795, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove96), (EN.Certificate.SharedKeys.v08095, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove106), (EN.Certificate.SharedKeys.v11143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (EN.Certificate.SharedKeys.v11552, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (EN.Certificate.SharedKeys.v07812, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove18), (EN.Certificate.SharedKeys.v08125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (EN.Certificate.SharedKeys.v11151, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11558, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v11178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (EN.Certificate.SharedKeys.v11558, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove107), (EN.Certificate.SharedKeys.v11816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-828345) 8388608, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 954, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove0), (EN.Certificate.SharedKeys.v07460, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove17), (EN.Certificate.SharedKeys.v07812, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove18), (EN.Certificate.SharedKeys.v07812, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove108), (EN.Certificate.SharedKeys.v08125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove10), (EN.Certificate.SharedKeys.v10951, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove19), (EN.Certificate.SharedKeys.v11151, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (EN.Certificate.SharedKeys.v11558, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v10951, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove109), (EN.Certificate.SharedKeys.v11178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove22), (EN.Certificate.SharedKeys.v11151, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove13), (EN.Certificate.SharedKeys.v11558, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove107), (EN.Certificate.SharedKeys.v11770, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove23), (EN.Certificate.SharedKeys.v11816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove110), (EN.Certificate.SharedKeys.v11900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-841073) 33554432, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01742, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove105), (EN.Certificate.SharedKeys.v07426, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove26), (EN.Certificate.SharedKeys.v07737, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (EN.Certificate.SharedKeys.v07795, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove3), (EN.Certificate.SharedKeys.v08095, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (EN.Certificate.SharedKeys.v10947, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove28), (EN.Certificate.SharedKeys.v11143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (EN.Certificate.SharedKeys.v11143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove111), (EN.Certificate.SharedKeys.v11552, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (EN.Certificate.SharedKeys.v10951, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove19), (EN.Certificate.SharedKeys.v11151, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (EN.Certificate.SharedKeys.v11558, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v11770, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove23), (EN.Certificate.SharedKeys.v11816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove110), (EN.Certificate.SharedKeys.v11900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01739 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-841073) 33554432, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01742, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove105), (EN.Certificate.SharedKeys.v07426, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove26), (EN.Certificate.SharedKeys.v07737, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove27), (EN.Certificate.SharedKeys.v07795, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove3), (EN.Certificate.SharedKeys.v08095, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove4), (EN.Certificate.SharedKeys.v10947, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove28), (EN.Certificate.SharedKeys.v11143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove29), (EN.Certificate.SharedKeys.v11143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove111), (EN.Certificate.SharedKeys.v11552, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove8), (EN.Certificate.SharedKeys.v10951, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove19), (EN.Certificate.SharedKeys.v11151, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove20), (EN.Certificate.SharedKeys.v11178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove11), (EN.Certificate.SharedKeys.v11558, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove12), (EN.Certificate.SharedKeys.v11770, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove23), (EN.Certificate.SharedKeys.v11816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove24), (EN.Certificate.SharedKeys.v11816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove110), (EN.Certificate.SharedKeys.v11900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1762905297843525031455902187253) 35494216806390423241907689750528, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07461, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove112), (EN.Certificate.SharedKeys.v17067, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (EN.Certificate.SharedKeys.v17524, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (EN.Certificate.SharedKeys.v19012, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v20379, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v20222, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v24770, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v25323, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v26145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v28942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v24782, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (EN.Certificate.SharedKeys.v25323, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove113), (EN.Certificate.SharedKeys.v26148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v28942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove114), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove115), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove116), (EN.Certificate.SharedKeys.v30508, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v35155, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v30653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v35668, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35717, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3333121) 67108864, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07461, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove112), (EN.Certificate.SharedKeys.v17067, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (EN.Certificate.SharedKeys.v17524, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (EN.Certificate.SharedKeys.v19012, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v20379, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v20222, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v24770, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v25323, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v26145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v28942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v24782, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (EN.Certificate.SharedKeys.v25323, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove113), (EN.Certificate.SharedKeys.v26148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v28942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove114), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove115), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove116), (EN.Certificate.SharedKeys.v30508, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v35155, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v30653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v35668, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35717, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-120851082359262741298620752901) 20282409603651670423947251286016, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7926, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07460, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v17678, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove79), (EN.Certificate.SharedKeys.v19012, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v19012, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove117), (EN.Certificate.SharedKeys.v20379, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v23620, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove118), (EN.Certificate.SharedKeys.v23925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v19220, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v19220, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove119), (EN.Certificate.SharedKeys.v26148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v26145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (EN.Certificate.SharedKeys.v28942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove114), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove120), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove116), (EN.Certificate.SharedKeys.v20892, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove121), (EN.Certificate.SharedKeys.v35668, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35773, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove122), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3321674940984489607654264615703) 141976867225561692967630759002112, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07459, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v20007, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove87), (EN.Certificate.SharedKeys.v20222, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20222, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove123), (EN.Certificate.SharedKeys.v20667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23620, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove118), (EN.Certificate.SharedKeys.v23925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v29665, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v29665, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove124), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (EN.Certificate.SharedKeys.v29927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove115), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove120), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove116), (EN.Certificate.SharedKeys.v35683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove90), (EN.Certificate.SharedKeys.v35717, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35717, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove125), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35773, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove122), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (44239610901864986866889061901) 5070602400912917605986812821504, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07458, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove112), (EN.Certificate.SharedKeys.v18836, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove92), (EN.Certificate.SharedKeys.v24770, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v24782, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (EN.Certificate.SharedKeys.v25323, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v19220, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29665, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v20819, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (EN.Certificate.SharedKeys.v30508, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v30508, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove126), (EN.Certificate.SharedKeys.v35155, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v20892, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove121), (EN.Certificate.SharedKeys.v35668, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove90), (EN.Certificate.SharedKeys.v35717, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35717, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove125), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35773, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove122), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07457 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (146377) 16777216, #[(⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07458, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove112), (EN.Certificate.SharedKeys.v18836, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove92), (EN.Certificate.SharedKeys.v24770, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v24782, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (EN.Certificate.SharedKeys.v25323, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v19220, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29665, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29722, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33193, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33856, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v20819, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (EN.Certificate.SharedKeys.v30508, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v30508, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove126), (EN.Certificate.SharedKeys.v35155, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v20892, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove121), (EN.Certificate.SharedKeys.v35668, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove90), (EN.Certificate.SharedKeys.v35717, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35717, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove125), (EN.Certificate.SharedKeys.v35754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35773, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove86), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove122), (EN.Certificate.SharedKeys.v35860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1276943988625270215799404406371725) 15333501660360662840504121972228096, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07468, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v17068, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (EN.Certificate.SharedKeys.v17525, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (EN.Certificate.SharedKeys.v19005, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v20381, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v20223, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20668, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23710, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v24771, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v25324, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v26134, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v28944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33190, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v24784, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (EN.Certificate.SharedKeys.v25328, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (EN.Certificate.SharedKeys.v26135, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v28949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v29732, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29935, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33198, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v30499, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v30645, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v35669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35718, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35755, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35817, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35861, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2035) 32768, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07467, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v17078, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove63), (EN.Certificate.SharedKeys.v17525, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (EN.Certificate.SharedKeys.v19007, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (EN.Certificate.SharedKeys.v20381, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v20231, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (EN.Certificate.SharedKeys.v20668, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23720, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v24793, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (EN.Certificate.SharedKeys.v25324, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v26137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29743, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33211, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v24796, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove71), (EN.Certificate.SharedKeys.v25328, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (EN.Certificate.SharedKeys.v26139, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (EN.Certificate.SharedKeys.v28949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v29747, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (EN.Certificate.SharedKeys.v29935, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33216, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v30501, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v30646, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35724, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35755, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35823, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35861, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (663060650211167519961956844018623) 15333501660360662840504121972228096, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07466, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v17674, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove79), (EN.Certificate.SharedKeys.v19005, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v19007, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (EN.Certificate.SharedKeys.v20381, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v23621, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23710, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23720, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v19213, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26134, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v33102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33190, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33211, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v19215, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (EN.Certificate.SharedKeys.v26135, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v26139, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (EN.Certificate.SharedKeys.v28949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v33108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33198, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33216, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v20888, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30645, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30646, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35817, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35823, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35861, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4532281) 33554432, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07465, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v20008, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove87), (EN.Certificate.SharedKeys.v20223, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20231, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (EN.Certificate.SharedKeys.v20668, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23621, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23710, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23720, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v29667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29743, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33190, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33211, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v29672, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (EN.Certificate.SharedKeys.v29732, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29747, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (EN.Certificate.SharedKeys.v29935, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33198, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33216, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v35674, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (EN.Certificate.SharedKeys.v35718, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35724, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35755, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35817, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35823, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35861, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (904778197571770092092597243272963) 7666750830180331420252060986114048, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07464, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v18834, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove92), (EN.Certificate.SharedKeys.v24771, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v24793, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (EN.Certificate.SharedKeys.v25324, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v19213, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26134, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29743, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33190, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33211, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33860, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v20813, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (EN.Certificate.SharedKeys.v30499, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v30501, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v20888, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30645, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30646, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35674, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (EN.Certificate.SharedKeys.v35718, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35724, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35755, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35817, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35823, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35861, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07462 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (14243433) 67108864, #[(⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07463, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v18839, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove104), (EN.Certificate.SharedKeys.v24784, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (EN.Certificate.SharedKeys.v24796, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove71), (EN.Certificate.SharedKeys.v25328, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (EN.Certificate.SharedKeys.v19215, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (EN.Certificate.SharedKeys.v26135, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v26139, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (EN.Certificate.SharedKeys.v28949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v29672, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (EN.Certificate.SharedKeys.v29732, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29747, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (EN.Certificate.SharedKeys.v29935, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33198, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33216, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v20813, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (EN.Certificate.SharedKeys.v30499, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v30501, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v20888, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30645, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30646, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35674, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (EN.Certificate.SharedKeys.v35718, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35724, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35755, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35817, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35823, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35861, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-575915886206089145883194014207) 5070602400912917605986812821504, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07473, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove101), (EN.Certificate.SharedKeys.v17079, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove31), (EN.Certificate.SharedKeys.v17526, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove32), (EN.Certificate.SharedKeys.v19004, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v20384, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v20233, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v24798, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v25330, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v26133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v28954, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v24798, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove47), (EN.Certificate.SharedKeys.v25330, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove48), (EN.Certificate.SharedKeys.v26133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v28954, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v29753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v30498, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v35162, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v30644, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v35670, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35824, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35862, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-952773) 8388608, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-367189254625491146893993738745570009) 12144133315005644969679264602004652032, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07472, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v17672, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove79), (EN.Certificate.SharedKeys.v19004, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove33), (EN.Certificate.SharedKeys.v19004, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove64), (EN.Certificate.SharedKeys.v20384, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove34), (EN.Certificate.SharedKeys.v23623, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v19212, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28954, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v33118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v19212, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove83), (EN.Certificate.SharedKeys.v26133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove49), (EN.Certificate.SharedKeys.v26133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove72), (EN.Certificate.SharedKeys.v28954, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove50), (EN.Certificate.SharedKeys.v33118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v20887, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30644, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30644, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35670, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35824, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35824, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35862, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1289957) 33554432, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07471, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove30), (EN.Certificate.SharedKeys.v20010, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove87), (EN.Certificate.SharedKeys.v20233, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove35), (EN.Certificate.SharedKeys.v20233, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove65), (EN.Certificate.SharedKeys.v20669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove36), (EN.Certificate.SharedKeys.v23623, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove80), (EN.Certificate.SharedKeys.v23725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove37), (EN.Certificate.SharedKeys.v23725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove66), (EN.Certificate.SharedKeys.v23930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove38), (EN.Certificate.SharedKeys.v29675, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v29675, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove89), (EN.Certificate.SharedKeys.v29753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove51), (EN.Certificate.SharedKeys.v29753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove73), (EN.Certificate.SharedKeys.v29941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove52), (EN.Certificate.SharedKeys.v33118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove84), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove53), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove74), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove54), (EN.Certificate.SharedKeys.v35671, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (EN.Certificate.SharedKeys.v35725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35824, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35824, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35862, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07469 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-7121779) 67108864, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07470, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove91), (EN.Certificate.SharedKeys.v18837, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove127), (EN.Certificate.SharedKeys.v24798, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove39), (EN.Certificate.SharedKeys.v24798, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove67), (EN.Certificate.SharedKeys.v25330, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove40), (EN.Certificate.SharedKeys.v19212, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove81), (EN.Certificate.SharedKeys.v26133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove41), (EN.Certificate.SharedKeys.v26133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove68), (EN.Certificate.SharedKeys.v28954, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove42), (EN.Certificate.SharedKeys.v29675, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove88), (EN.Certificate.SharedKeys.v29753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove43), (EN.Certificate.SharedKeys.v29753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove69), (EN.Certificate.SharedKeys.v29941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove44), (EN.Certificate.SharedKeys.v33118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove82), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove45), (EN.Certificate.SharedKeys.v33226, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove70), (EN.Certificate.SharedKeys.v33876, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove46), (EN.Certificate.SharedKeys.v20812, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove93), (EN.Certificate.SharedKeys.v30498, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove55), (EN.Certificate.SharedKeys.v30498, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove75), (EN.Certificate.SharedKeys.v35162, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove56), (EN.Certificate.SharedKeys.v20887, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove85), (EN.Certificate.SharedKeys.v30644, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove57), (EN.Certificate.SharedKeys.v30644, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove76), (EN.Certificate.SharedKeys.v35670, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove58), (EN.Certificate.SharedKeys.v35671, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove103), (EN.Certificate.SharedKeys.v35725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove59), (EN.Certificate.SharedKeys.v35725, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove77), (EN.Certificate.SharedKeys.v35756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove60), (EN.Certificate.SharedKeys.v35761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove102), (EN.Certificate.SharedKeys.v35824, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove61), (EN.Certificate.SharedKeys.v35824, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove78), (EN.Certificate.SharedKeys.v35862, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove62)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-7121779) 67108864, #[(⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-102133) 16777216, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove128), (EN.Certificate.SharedKeys.v04374, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove129), (EN.Certificate.SharedKeys.v04467, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove130), (EN.Certificate.SharedKeys.v07868, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v08138, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v07868, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08138, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11257, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11607, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v07870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v08139, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove138), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11608, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11608, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11905, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-102133) 16777216, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-208883) 8388608, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -4), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01753, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07477, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove146), (EN.Certificate.SharedKeys.v07870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v07870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove147), (EN.Certificate.SharedKeys.v08139, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove138), (EN.Certificate.SharedKeys.v10973, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11608, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v10973, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11608, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11773, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11905, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-378619) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove154), (EN.Certificate.SharedKeys.v07475, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (EN.Certificate.SharedKeys.v07868, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v07868, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08138, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v10972, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11257, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11257, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11607, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v10973, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11608, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11773, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11905, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01752 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-378619) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove154), (EN.Certificate.SharedKeys.v07475, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (EN.Certificate.SharedKeys.v07868, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v07868, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08138, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v10972, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11257, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11257, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11607, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v10973, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11258, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11608, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11773, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11833, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11905, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-157869) 33554432, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07478, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove159), (EN.Certificate.SharedKeys.v17080, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (EN.Certificate.SharedKeys.v17527, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19492, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v20385, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20236, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20671, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23932, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24801, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v25333, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v28957, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24801, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v25333, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v28957, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34863, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v35163, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35640, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35863, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35983, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36070, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-157869) 33554432, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-191873) 16777216, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07477, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (EN.Certificate.SharedKeys.v19492, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v19492, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20385, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v23627, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23932, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v22839, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28957, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v33119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v22839, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28957, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v33119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30658, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35640, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35640, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35863, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v36018, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36070, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36070, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (88489) 67108864, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07476, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v20013, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (EN.Certificate.SharedKeys.v20236, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20236, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20671, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23627, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23728, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23932, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v29677, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (EN.Certificate.SharedKeys.v29754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v29677, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove213), (EN.Certificate.SharedKeys.v29754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v35894, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35983, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36018, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36070, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36070, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07474 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (316915) 67108864, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07475, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove217), (EN.Certificate.SharedKeys.v22496, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove218), (EN.Certificate.SharedKeys.v24801, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v24801, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25333, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v22839, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26690, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28957, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29677, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (EN.Certificate.SharedKeys.v29754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33227, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v30323, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34863, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34863, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35163, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30658, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35640, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35640, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35863, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35894, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35983, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36018, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36070, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36070, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (316915) 67108864, #[(⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-97041) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01772, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v04380, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove129), (EN.Certificate.SharedKeys.v04471, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (EN.Certificate.SharedKeys.v07876, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v08144, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v07887, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08149, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11271, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v07887, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v08149, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11271, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11276, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11625, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11843, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11914, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-91439) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01768, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v04391, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove224), (EN.Certificate.SharedKeys.v04471, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (EN.Certificate.SharedKeys.v07895, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08144, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v07900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08149, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11284, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v07900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove147), (EN.Certificate.SharedKeys.v08149, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11284, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11289, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11625, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11849, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11914, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-100537) 67108864, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01765, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07482, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (EN.Certificate.SharedKeys.v07876, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v07895, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08144, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v10979, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11271, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11284, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v10979, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11271, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11284, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11843, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11849, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11914, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01763 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (8853) 1048576, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove226), (EN.Certificate.SharedKeys.v07487, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove227), (EN.Certificate.SharedKeys.v07887, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v07900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08149, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v10979, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11271, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11284, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11620, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v10984, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (EN.Certificate.SharedKeys.v11276, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11289, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11625, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11843, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11849, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11914, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (8853) 1048576, #[(⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (82221) 16777216, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07484, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17081, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (EN.Certificate.SharedKeys.v17528, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19470, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v20386, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20237, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20672, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23933, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24802, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v25334, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33229, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24802, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v25334, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33229, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34865, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v35165, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35642, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35865, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35937, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35984, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36071, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-532827) 33554432, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07483, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17084, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove228), (EN.Certificate.SharedKeys.v17528, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19477, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20386, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20240, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20672, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23732, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23933, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24806, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25334, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29759, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33232, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24806, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (EN.Certificate.SharedKeys.v25334, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29759, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33232, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34867, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35165, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35644, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35865, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35939, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35984, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36073, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-56427) 8388608, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07482, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (EN.Certificate.SharedKeys.v19470, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v19477, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20386, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v23628, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23732, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23933, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v22816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v33120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33229, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33232, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v22816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v33120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33229, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33232, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30638, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35642, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35644, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35865, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v36019, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36071, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36073, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (125247) 67108864, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07481, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v20014, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (EN.Certificate.SharedKeys.v20237, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20240, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20672, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23628, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23729, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23732, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23933, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v29678, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove230), (EN.Certificate.SharedKeys.v29756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29759, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33229, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33232, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v29678, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove231), (EN.Certificate.SharedKeys.v29756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29759, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33229, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33232, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v35895, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35937, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35939, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35984, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36019, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36071, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36073, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08880
end
