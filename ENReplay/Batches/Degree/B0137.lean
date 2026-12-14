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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08640
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927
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
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨927, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07402 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-582085) 67108864, #[(⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07403, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove123), (EN.Certificate.SharedKeys.v24211, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove124), (EN.Certificate.SharedKeys.v24626, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove74), (EN.Certificate.SharedKeys.v25235, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove102), (EN.Certificate.SharedKeys.v25307, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove75), (EN.Certificate.SharedKeys.v27600, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove117), (EN.Certificate.SharedKeys.v27722, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove133), (EN.Certificate.SharedKeys.v28651, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove103), (EN.Certificate.SharedKeys.v28916, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove77), (EN.Certificate.SharedKeys.v27600, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove125), (EN.Certificate.SharedKeys.v27722, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove136), (EN.Certificate.SharedKeys.v28651, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove104), (EN.Certificate.SharedKeys.v28916, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove79), (EN.Certificate.SharedKeys.v32417, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove118), (EN.Certificate.SharedKeys.v32523, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove80), (EN.Certificate.SharedKeys.v32957, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove105), (EN.Certificate.SharedKeys.v33084, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove81), (EN.Certificate.SharedKeys.v32551, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove126), (EN.Certificate.SharedKeys.v34715, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove130), (EN.Certificate.SharedKeys.v34833, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove110), (EN.Certificate.SharedKeys.v34862, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove91), (EN.Certificate.SharedKeys.v35086, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove121), (EN.Certificate.SharedKeys.v35137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove92), (EN.Certificate.SharedKeys.v35393, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove111), (EN.Certificate.SharedKeys.v35454, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove93), (EN.Certificate.SharedKeys.v35086, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove127), (EN.Certificate.SharedKeys.v35137, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove94), (EN.Certificate.SharedKeys.v35393, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove112), (EN.Certificate.SharedKeys.v35454, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove95), (EN.Certificate.SharedKeys.v35534, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove122), (EN.Certificate.SharedKeys.v35579, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove96), (EN.Certificate.SharedKeys.v35606, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove113), (EN.Certificate.SharedKeys.v35639, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove97)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00927.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-582085) 67108864, #[(⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44351, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58943, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59326, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59391, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (7144177) 67108864, #[(⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01707, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v04321, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove142), (EN.Certificate.SharedKeys.v04450, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove143), (EN.Certificate.SharedKeys.v07714, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v08070, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07783, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v08109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v11118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07783, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (EN.Certificate.SharedKeys.v08109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (EN.Certificate.SharedKeys.v11118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11171, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11789, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-913481) 16777216, #[(⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01703, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v04363, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove158), (EN.Certificate.SharedKeys.v04450, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove143), (EN.Certificate.SharedKeys.v07825, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (EN.Certificate.SharedKeys.v08070, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (EN.Certificate.SharedKeys.v08109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v11199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove162), (EN.Certificate.SharedKeys.v08109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (EN.Certificate.SharedKeys.v11199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11231, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11824, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2464953) 33554432, #[(⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01700, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07410, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove166), (EN.Certificate.SharedKeys.v07714, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v07825, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (EN.Certificate.SharedKeys.v08070, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v10932, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (EN.Certificate.SharedKeys.v11118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10932, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove168), (EN.Certificate.SharedKeys.v11118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11763, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11789, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11824, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01698 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-193061) 67108864, #[(⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01699, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove170), (EN.Certificate.SharedKeys.v07440, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove171), (EN.Certificate.SharedKeys.v07783, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v07843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (EN.Certificate.SharedKeys.v08109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v10932, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (EN.Certificate.SharedKeys.v11118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11528, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10957, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove172), (EN.Certificate.SharedKeys.v11171, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11231, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11578, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11763, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11789, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11824, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-193061) 67108864, #[(⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (381729) 67108864, #[(⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07412, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17056, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove174), (EN.Certificate.SharedKeys.v17516, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v18986, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v20362, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20656, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23689, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23913, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24756, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v25310, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29709, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24756, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (EN.Certificate.SharedKeys.v25310, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29709, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30485, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30631, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35708, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35746, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35807, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1310337) 16777216, #[(⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07411, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17073, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove206), (EN.Certificate.SharedKeys.v17516, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v18993, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20362, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20225, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20656, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23913, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24786, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25310, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29733, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24786, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (EN.Certificate.SharedKeys.v25310, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29733, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30492, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30639, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35719, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35746, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35818, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2950045968590316679310688059566503665) 48576533260022579878717058408018608128, #[(⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07410, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17667, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove222), (EN.Certificate.SharedKeys.v18986, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v18993, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20362, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v23611, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23689, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23913, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v19198, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v33085, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v19198, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (EN.Certificate.SharedKeys.v26106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v26116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v33085, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v20882, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30631, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30639, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35766, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35807, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35818, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (27493530663838006390765978938811273) 3469752375715898562765504172001329152, #[(⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07409, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v19998, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove230), (EN.Certificate.SharedKeys.v20205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20225, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20656, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23611, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23689, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23913, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v29660, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (EN.Certificate.SharedKeys.v29709, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29733, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33085, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v29660, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (EN.Certificate.SharedKeys.v29709, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29733, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33085, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v35676, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35708, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35719, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35746, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35766, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35807, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35818, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07407 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1175157) 67108864, #[(⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07408, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove234), (EN.Certificate.SharedKeys.v18829, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove235), (EN.Certificate.SharedKeys.v24756, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v24786, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25310, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v19198, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26106, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29660, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (EN.Certificate.SharedKeys.v29709, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29733, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33085, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33843, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v20806, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (EN.Certificate.SharedKeys.v30485, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v30492, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v20882, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30631, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30639, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35676, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35708, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35719, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35746, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35766, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35807, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35818, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1175157) 67108864, #[(⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1610817) 16777216, #[(⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01723, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v04327, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove142), (EN.Certificate.SharedKeys.v04455, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove143), (EN.Certificate.SharedKeys.v07725, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v08080, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07727, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v08082, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v11124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11534, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07789, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (EN.Certificate.SharedKeys.v08114, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (EN.Certificate.SharedKeys.v11129, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11131, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11541, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11890, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2434507) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01719, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v04369, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove158), (EN.Certificate.SharedKeys.v04455, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove143), (EN.Certificate.SharedKeys.v07830, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (EN.Certificate.SharedKeys.v08080, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07832, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (EN.Certificate.SharedKeys.v08082, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v11205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11534, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07849, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove162), (EN.Certificate.SharedKeys.v08114, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (EN.Certificate.SharedKeys.v11210, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11212, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11541, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11829, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11890, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-222367) 4194304, #[(⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01715, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07417, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove171), (EN.Certificate.SharedKeys.v07727, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v07832, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (EN.Certificate.SharedKeys.v08082, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v10935, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (EN.Certificate.SharedKeys.v11124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11534, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10942, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove172), (EN.Certificate.SharedKeys.v11131, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11212, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11541, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11766, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11829, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11890, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1383093) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01716, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07415, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove166), (EN.Certificate.SharedKeys.v07725, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v07830, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (EN.Certificate.SharedKeys.v08080, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v10935, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (EN.Certificate.SharedKeys.v11124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11534, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10940, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove168), (EN.Certificate.SharedKeys.v11129, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11210, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11766, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11829, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11890, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01713 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (449821) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01714, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07446, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove237), (EN.Certificate.SharedKeys.v07789, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (EN.Certificate.SharedKeys.v07849, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove162), (EN.Certificate.SharedKeys.v08114, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (EN.Certificate.SharedKeys.v10940, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove168), (EN.Certificate.SharedKeys.v11129, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11210, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11539, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v10942, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove172), (EN.Certificate.SharedKeys.v11131, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11212, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11541, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11766, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11829, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11890, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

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
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2142603) 67108864, #[(⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07419, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17057, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove174), (EN.Certificate.SharedKeys.v17517, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v18990, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v20364, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20207, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20658, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23691, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24757, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v25311, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v28921, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29710, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29916, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33173, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33844, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24759, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (EN.Certificate.SharedKeys.v25312, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v28922, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29711, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29917, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33174, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33845, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30488, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v35661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35709, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35747, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35808, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-431621) 33554432, #[(⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07418, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17074, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove206), (EN.Certificate.SharedKeys.v17517, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v18998, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20364, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20226, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20658, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24787, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25311, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28921, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29734, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29916, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33200, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33844, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24788, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (EN.Certificate.SharedKeys.v25312, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28922, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29735, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29917, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33201, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33845, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30496, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30642, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35720, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35747, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35819, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (5674372657570125208882196867587591) 72168616321593328056608810185261056, #[(⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07417, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17670, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove222), (EN.Certificate.SharedKeys.v18990, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v18998, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20364, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v23612, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23691, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v19202, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28921, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v33086, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33173, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33200, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33844, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v19205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (EN.Certificate.SharedKeys.v26111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v26124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28922, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v33087, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33174, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33201, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33845, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v20885, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30642, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35769, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35808, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35819, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1990587215944993484835100786136823011) 13856374333745918986868891555570122752, #[(⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07416, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v19999, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove230), (EN.Certificate.SharedKeys.v20207, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20226, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20658, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23612, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23691, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23915, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v29661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove238), (EN.Certificate.SharedKeys.v29710, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29734, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29916, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33086, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33173, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33200, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33844, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v29662, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (EN.Certificate.SharedKeys.v29711, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29735, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29917, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33087, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33174, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33201, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33845, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v35679, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35709, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35720, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35747, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35769, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35808, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35819, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (889761) 67108864, #[(⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07415, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v18832, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove235), (EN.Certificate.SharedKeys.v24757, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v24787, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25311, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v19202, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26122, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28921, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove238), (EN.Certificate.SharedKeys.v29710, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29734, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29916, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33086, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33173, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33200, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33844, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v20809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (EN.Certificate.SharedKeys.v30488, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v30496, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v20885, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30642, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35679, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35709, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35720, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35747, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35769, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35808, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35819, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07413 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1766625) 67108864, #[(⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07414, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v18835, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove239), (EN.Certificate.SharedKeys.v24759, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (EN.Certificate.SharedKeys.v24788, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (EN.Certificate.SharedKeys.v25312, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v19205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (EN.Certificate.SharedKeys.v26111, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v26124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28922, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29662, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (EN.Certificate.SharedKeys.v29711, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29735, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29917, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33087, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33174, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33201, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33845, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v20809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (EN.Certificate.SharedKeys.v30488, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v30496, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35147, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v20885, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30642, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35679, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35709, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35720, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35747, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35769, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35808, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35819, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-107) 32768, #[(⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01735, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove240), (EN.Certificate.SharedKeys.v04339, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove142), (EN.Certificate.SharedKeys.v04460, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove143), (EN.Certificate.SharedKeys.v07733, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v08088, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07803, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v08120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11548, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07803, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (EN.Certificate.SharedKeys.v08120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11548, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11184, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11584, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11811, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11896, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-107) 32768, #[(⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3238011) 67108864, #[(⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -4), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01732, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07423, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove166), (EN.Certificate.SharedKeys.v07733, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v07733, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (EN.Certificate.SharedKeys.v08088, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v10938, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove241), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11548, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10938, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove242), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11548, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11768, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove243), (EN.Certificate.SharedKeys.v11811, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11811, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11896, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01730 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (103417) 67108864, #[(⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01731, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove170), (EN.Certificate.SharedKeys.v07453, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove171), (EN.Certificate.SharedKeys.v07803, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v07803, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (EN.Certificate.SharedKeys.v08120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v10938, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove241), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11138, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11548, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10963, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove172), (EN.Certificate.SharedKeys.v11184, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11184, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11584, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11768, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove243), (EN.Certificate.SharedKeys.v11811, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11811, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11896, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (103417) 67108864, #[(⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-105378912607421984098598058392686453) 6928187166872959493434445777785061376, #[(⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07424, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove244), (EN.Certificate.SharedKeys.v17059, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove174), (EN.Certificate.SharedKeys.v17518, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v18987, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v20365, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20208, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20659, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23692, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23916, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24760, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v25313, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v28923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29918, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33846, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24760, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (EN.Certificate.SharedKeys.v25313, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v28923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29918, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33846, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30486, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v35148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30633, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v35662, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35710, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35748, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35854, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1020737) 67108864, #[(⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (24533790496744580331539111980277603) 1154697861145493248905740962964176896, #[(⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07423, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17668, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove222), (EN.Certificate.SharedKeys.v18987, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v18987, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20365, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v23613, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23692, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23692, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23916, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v19199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v33088, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33846, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v19199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v33088, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33846, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v20883, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30633, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30633, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35662, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35767, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35854, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-189708922198169912237822891632832401) 13856374333745918986868891555570122752, #[(⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07422, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v20000, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove230), (EN.Certificate.SharedKeys.v20208, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20208, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20659, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23613, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23692, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23692, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23916, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v29663, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (EN.Certificate.SharedKeys.v29712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29918, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33088, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33846, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v29663, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (EN.Certificate.SharedKeys.v29712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29918, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33088, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33846, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v35677, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35710, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35710, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35748, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35767, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35854, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07420 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-489180618627917735675076092637598675) 13856374333745918986868891555570122752, #[(⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07421, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove234), (EN.Certificate.SharedKeys.v18830, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove235), (EN.Certificate.SharedKeys.v24760, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v24760, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25313, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v19199, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26107, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29663, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (EN.Certificate.SharedKeys.v29712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29918, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33088, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33175, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33846, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v20807, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (EN.Certificate.SharedKeys.v30486, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v30486, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35148, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v20883, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30633, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30633, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35662, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35677, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35710, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35710, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35748, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35767, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35854, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2369187) 67108864, #[(⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59126, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61115, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61119, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2851937) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01747, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v04346, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove245), (EN.Certificate.SharedKeys.v04464, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove143), (EN.Certificate.SharedKeys.v07796, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (EN.Certificate.SharedKeys.v08096, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07740, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (EN.Certificate.SharedKeys.v08098, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove246), (EN.Certificate.SharedKeys.v11145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove247), (EN.Certificate.SharedKeys.v11553, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07810, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove248), (EN.Certificate.SharedKeys.v08124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (EN.Certificate.SharedKeys.v11177, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11557, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11559, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove249), (EN.Certificate.SharedKeys.v11818, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove250), (EN.Certificate.SharedKeys.v11901, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-383283) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01748, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove251), (EN.Certificate.SharedKeys.v04345, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove142), (EN.Certificate.SharedKeys.v04464, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove143), (EN.Certificate.SharedKeys.v07738, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v08096, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07798, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v08098, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove246), (EN.Certificate.SharedKeys.v11144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11553, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (EN.Certificate.SharedKeys.v08124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (EN.Certificate.SharedKeys.v11150, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11557, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11179, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11559, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove249), (EN.Certificate.SharedKeys.v11817, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11901, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3467351) 33554432, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01743, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07429, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove252), (EN.Certificate.SharedKeys.v07798, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v07740, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (EN.Certificate.SharedKeys.v08098, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove246), (EN.Certificate.SharedKeys.v10948, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (EN.Certificate.SharedKeys.v11144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove247), (EN.Certificate.SharedKeys.v11553, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10952, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove253), (EN.Certificate.SharedKeys.v11179, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11559, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove249), (EN.Certificate.SharedKeys.v11771, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11817, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11818, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove250), (EN.Certificate.SharedKeys.v11901, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-218409) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01744, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07427, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove166), (EN.Certificate.SharedKeys.v07738, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v07796, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (EN.Certificate.SharedKeys.v08096, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v10948, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (EN.Certificate.SharedKeys.v11144, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11145, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove247), (EN.Certificate.SharedKeys.v11553, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10950, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove168), (EN.Certificate.SharedKeys.v11150, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11177, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11557, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11771, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11817, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11818, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove250), (EN.Certificate.SharedKeys.v11901, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01741 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-910453) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01742, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07458, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove237), (EN.Certificate.SharedKeys.v07809, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (EN.Certificate.SharedKeys.v07810, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove248), (EN.Certificate.SharedKeys.v08124, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove151), (EN.Certificate.SharedKeys.v10950, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove168), (EN.Certificate.SharedKeys.v11150, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11177, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11557, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v10952, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove253), (EN.Certificate.SharedKeys.v11179, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11559, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove249), (EN.Certificate.SharedKeys.v11771, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11817, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11818, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove250), (EN.Certificate.SharedKeys.v11901, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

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
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (984411778329532011585746360687) 10141204801825835211973625643008, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07431, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17060, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove174), (EN.Certificate.SharedKeys.v17519, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v18992, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v20367, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20209, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23693, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23918, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24761, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v25314, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v28925, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33176, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33847, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24762, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (EN.Certificate.SharedKeys.v25315, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26115, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v28926, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29714, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29920, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33177, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33848, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30490, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v35149, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30637, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v35663, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35711, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35749, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35810, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35855, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6872231) 67108864, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07430, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17065, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove206), (EN.Certificate.SharedKeys.v17519, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v18996, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20367, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20220, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23706, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23918, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24768, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25314, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26119, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28925, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29720, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33184, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33847, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24781, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (EN.Certificate.SharedKeys.v25315, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28926, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29727, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29920, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33192, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33848, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30494, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35149, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30641, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35663, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35715, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35749, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35814, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35855, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (13909001884941460301936767578889) 141976867225561692967630759002112, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07429, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17671, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove222), (EN.Certificate.SharedKeys.v18992, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v18996, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20367, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v23614, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23693, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23706, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23918, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v19203, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26119, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28925, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v33089, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33176, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33184, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33847, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v19206, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (EN.Certificate.SharedKeys.v26115, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v26120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28926, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v33090, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33177, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33192, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33848, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v20886, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30637, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30641, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35663, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35770, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35810, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35814, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35855, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (77116835560605828755290873237) 10141204801825835211973625643008, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07428, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v20001, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove230), (EN.Certificate.SharedKeys.v20209, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20220, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20661, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23614, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23693, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23706, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23918, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v29664, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (EN.Certificate.SharedKeys.v29713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29720, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33089, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33176, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33184, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33847, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v29665, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (EN.Certificate.SharedKeys.v29714, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29727, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29920, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33090, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33177, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33192, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33848, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v35680, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35711, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35715, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35749, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35770, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35810, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35814, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35855, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-674043) 8388608, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07427, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v18833, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove235), (EN.Certificate.SharedKeys.v24761, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v24768, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25314, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v19203, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26113, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26119, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28925, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29664, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (EN.Certificate.SharedKeys.v29713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29720, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29919, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33089, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33176, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33184, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33847, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v20810, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (EN.Certificate.SharedKeys.v30490, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v30494, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35149, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v20886, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30637, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30641, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35663, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35680, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35711, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35715, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35749, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35770, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35810, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35814, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35855, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07425 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (872619) 67108864, #[(⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07426, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v18836, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove239), (EN.Certificate.SharedKeys.v24762, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (EN.Certificate.SharedKeys.v24781, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (EN.Certificate.SharedKeys.v25315, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v19206, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (EN.Certificate.SharedKeys.v26115, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v26120, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28926, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29665, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (EN.Certificate.SharedKeys.v29714, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29727, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29920, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33090, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33177, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33192, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33848, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v20810, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (EN.Certificate.SharedKeys.v30490, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v30494, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35149, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v20886, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30637, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30641, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35663, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35680, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35711, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35715, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35749, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35770, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35810, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35814, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35855, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (68506812525724035623437066355) 1267650600228229401496703205376, #[(⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07437, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17061, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove174), (EN.Certificate.SharedKeys.v17520, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v18989, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v20369, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20210, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20662, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23695, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23920, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24763, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v25316, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29717, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33181, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24763, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (EN.Certificate.SharedKeys.v25316, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29717, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33181, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30487, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30634, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v35664, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35750, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35811, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35856, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-205123) 33554432, #[(⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07436, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17075, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove206), (EN.Certificate.SharedKeys.v17520, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v18995, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20369, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20227, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20662, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23715, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23920, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24789, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25316, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29738, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24789, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (EN.Certificate.SharedKeys.v25316, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29738, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30493, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30640, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35664, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35721, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35750, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35820, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35856, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1403427) 67108864, #[(⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15292, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07435, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17669, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove222), (EN.Certificate.SharedKeys.v18989, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v18995, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20369, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v23615, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23695, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23715, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23920, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v19201, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v33094, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33181, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v19201, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (EN.Certificate.SharedKeys.v26109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v26118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v33094, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33181, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v20884, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30634, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30640, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35664, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35762, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35811, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35820, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35856, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (112697) 8388608, #[(⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07434, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v20002, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove230), (EN.Certificate.SharedKeys.v20210, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20227, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20662, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23615, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23695, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23715, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23920, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v29668, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (EN.Certificate.SharedKeys.v29717, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29738, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33094, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33181, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v29668, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove232), (EN.Certificate.SharedKeys.v29717, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29738, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33094, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33181, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v35672, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35721, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35750, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35762, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35811, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35820, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35856, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07432 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (282218079806500231617979897535170117) 13856374333745918986868891555570122752, #[(⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07433, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove234), (EN.Certificate.SharedKeys.v18831, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove235), (EN.Certificate.SharedKeys.v24763, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v24789, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25316, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v19201, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26109, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26118, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28928, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29668, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove231), (EN.Certificate.SharedKeys.v29717, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29738, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29923, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33094, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33181, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33205, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33852, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v20808, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (EN.Certificate.SharedKeys.v30487, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v30493, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v20884, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30634, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30640, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35664, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35672, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove233), (EN.Certificate.SharedKeys.v35712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35721, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35750, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35762, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove229), (EN.Certificate.SharedKeys.v35811, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35820, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35856, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (1366833) 67108864, #[(⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2310741) 67108864, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01706, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v04320, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove142), (EN.Certificate.SharedKeys.v04449, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove254), (EN.Certificate.SharedKeys.v07712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v08068, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07782, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v08108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v11116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07785, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (EN.Certificate.SharedKeys.v08110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove255), (EN.Certificate.SharedKeys.v11117, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11527, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11579, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11788, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11883, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1926433) 67108864, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01702, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v04362, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove158), (EN.Certificate.SharedKeys.v04449, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove254), (EN.Certificate.SharedKeys.v07823, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (EN.Certificate.SharedKeys.v08068, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07842, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (EN.Certificate.SharedKeys.v08108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v11197, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07845, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove162), (EN.Certificate.SharedKeys.v08110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove255), (EN.Certificate.SharedKeys.v11198, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11527, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11232, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11579, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11823, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11883, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-884275) 33554432, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01696, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07442, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove237), (EN.Certificate.SharedKeys.v07785, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (EN.Certificate.SharedKeys.v07845, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove162), (EN.Certificate.SharedKeys.v08110, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove255), (EN.Certificate.SharedKeys.v10931, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove168), (EN.Certificate.SharedKeys.v11117, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11198, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11527, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v10958, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove172), (EN.Certificate.SharedKeys.v11172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11232, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11579, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11762, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11788, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11823, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11883, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1037711) 33554432, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01699, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07408, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove166), (EN.Certificate.SharedKeys.v07712, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v07823, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove159), (EN.Certificate.SharedKeys.v08068, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v10930, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (EN.Certificate.SharedKeys.v11116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11197, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10931, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove168), (EN.Certificate.SharedKeys.v11117, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11198, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove163), (EN.Certificate.SharedKeys.v11527, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11762, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11788, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11823, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11883, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01695 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2021793) 67108864, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01697, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v07439, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove171), (EN.Certificate.SharedKeys.v07782, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v07842, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove160), (EN.Certificate.SharedKeys.v08108, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v10930, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove167), (EN.Certificate.SharedKeys.v11116, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11197, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove161), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v10958, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove172), (EN.Certificate.SharedKeys.v11172, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11232, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove164), (EN.Certificate.SharedKeys.v11579, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11762, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove169), (EN.Certificate.SharedKeys.v11788, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11823, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove165), (EN.Certificate.SharedKeys.v11883, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1007293) 16777216, #[(⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07444, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17062, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove174), (EN.Certificate.SharedKeys.v17521, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v19008, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v20376, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20218, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20664, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23704, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23922, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24765, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v25318, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v28939, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29718, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29924, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33182, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24780, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (EN.Certificate.SharedKeys.v25326, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v28946, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29726, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29931, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33191, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33861, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30503, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30648, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v35665, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35812, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1863759) 33554432, #[(⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07443, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17076, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove206), (EN.Certificate.SharedKeys.v17521, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove175), (EN.Certificate.SharedKeys.v19015, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20376, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v20229, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20664, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23717, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23922, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v24791, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25318, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v26155, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28939, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29739, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29924, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33206, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v24795, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (EN.Certificate.SharedKeys.v25326, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v26160, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28946, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29744, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29931, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33861, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v30515, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v30655, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35665, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35722, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35821, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-443225545221593910794897971582530085) 6072066657502822484839632301002326016, #[(⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07442, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v17675, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove222), (EN.Certificate.SharedKeys.v19008, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove176), (EN.Certificate.SharedKeys.v19015, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove207), (EN.Certificate.SharedKeys.v20376, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove177), (EN.Certificate.SharedKeys.v23617, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23704, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23717, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23922, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v19216, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26155, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28939, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v33095, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33182, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33206, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v19223, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (EN.Certificate.SharedKeys.v26146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v26160, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28946, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v33103, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33191, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33861, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v20889, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30648, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30655, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35665, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35771, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove256), (EN.Certificate.SharedKeys.v35812, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35821, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-15735330323211404055494667696280049) 4048044438335214989893088200668217344, #[(⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7860, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07441, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v20004, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove230), (EN.Certificate.SharedKeys.v20218, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove178), (EN.Certificate.SharedKeys.v20229, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove208), (EN.Certificate.SharedKeys.v20664, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove179), (EN.Certificate.SharedKeys.v23617, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove223), (EN.Certificate.SharedKeys.v23704, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove180), (EN.Certificate.SharedKeys.v23717, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove209), (EN.Certificate.SharedKeys.v23922, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove181), (EN.Certificate.SharedKeys.v29660, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove238), (EN.Certificate.SharedKeys.v29718, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29739, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29924, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33095, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33182, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33206, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v29669, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove257), (EN.Certificate.SharedKeys.v29726, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29744, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29931, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33103, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33191, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33861, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v35681, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove258), (EN.Certificate.SharedKeys.v35713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35722, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35771, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove256), (EN.Certificate.SharedKeys.v35812, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35821, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (704679) 8388608, #[(⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07440, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v18829, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove259), (EN.Certificate.SharedKeys.v24765, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove182), (EN.Certificate.SharedKeys.v24791, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove210), (EN.Certificate.SharedKeys.v25318, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove183), (EN.Certificate.SharedKeys.v19216, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove224), (EN.Certificate.SharedKeys.v26140, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove184), (EN.Certificate.SharedKeys.v26155, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove211), (EN.Certificate.SharedKeys.v28939, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove185), (EN.Certificate.SharedKeys.v29660, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove238), (EN.Certificate.SharedKeys.v29718, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove186), (EN.Certificate.SharedKeys.v29739, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove212), (EN.Certificate.SharedKeys.v29924, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove187), (EN.Certificate.SharedKeys.v33095, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove225), (EN.Certificate.SharedKeys.v33182, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove188), (EN.Certificate.SharedKeys.v33206, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove213), (EN.Certificate.SharedKeys.v33853, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove189), (EN.Certificate.SharedKeys.v20815, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (EN.Certificate.SharedKeys.v30503, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v30515, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v20889, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30648, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30655, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35665, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35681, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove258), (EN.Certificate.SharedKeys.v35713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35722, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35771, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove256), (EN.Certificate.SharedKeys.v35812, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35821, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨954, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07438 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1183657) 67108864, #[(⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15292, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61115, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07439, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove173), (EN.Certificate.SharedKeys.v18840, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove239), (EN.Certificate.SharedKeys.v24780, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove190), (EN.Certificate.SharedKeys.v24795, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove214), (EN.Certificate.SharedKeys.v25326, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove191), (EN.Certificate.SharedKeys.v19223, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove226), (EN.Certificate.SharedKeys.v26146, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove192), (EN.Certificate.SharedKeys.v26160, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove215), (EN.Certificate.SharedKeys.v28946, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove193), (EN.Certificate.SharedKeys.v29669, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove257), (EN.Certificate.SharedKeys.v29726, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove194), (EN.Certificate.SharedKeys.v29744, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove216), (EN.Certificate.SharedKeys.v29931, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove195), (EN.Certificate.SharedKeys.v33103, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove227), (EN.Certificate.SharedKeys.v33191, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove196), (EN.Certificate.SharedKeys.v33212, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove217), (EN.Certificate.SharedKeys.v33861, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove197), (EN.Certificate.SharedKeys.v20815, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove236), (EN.Certificate.SharedKeys.v30503, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove198), (EN.Certificate.SharedKeys.v30515, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove218), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove199), (EN.Certificate.SharedKeys.v20889, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove228), (EN.Certificate.SharedKeys.v30648, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove200), (EN.Certificate.SharedKeys.v30655, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove219), (EN.Certificate.SharedKeys.v35665, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove201), (EN.Certificate.SharedKeys.v35681, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove258), (EN.Certificate.SharedKeys.v35713, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove202), (EN.Certificate.SharedKeys.v35722, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove220), (EN.Certificate.SharedKeys.v35751, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove203), (EN.Certificate.SharedKeys.v35771, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove256), (EN.Certificate.SharedKeys.v35812, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove204), (EN.Certificate.SharedKeys.v35821, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove221), (EN.Certificate.SharedKeys.v35857, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove205)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00954.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01711 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (3788089) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01722, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove141), (EN.Certificate.SharedKeys.v04326, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove142), (EN.Certificate.SharedKeys.v04454, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove254), (EN.Certificate.SharedKeys.v07724, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove144), (EN.Certificate.SharedKeys.v08079, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove145), (EN.Certificate.SharedKeys.v07724, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove146), (EN.Certificate.SharedKeys.v08079, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove147), (EN.Certificate.SharedKeys.v11123, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove148), (EN.Certificate.SharedKeys.v11533, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove149), (EN.Certificate.SharedKeys.v07791, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove150), (EN.Certificate.SharedKeys.v08115, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove255), (EN.Certificate.SharedKeys.v11130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove152), (EN.Certificate.SharedKeys.v11540, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove153), (EN.Certificate.SharedKeys.v11130, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove154), (EN.Certificate.SharedKeys.v11540, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove155), (EN.Certificate.SharedKeys.v11794, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove156), (EN.Certificate.SharedKeys.v11889, EN.Certificate.ReplayDegreeMaskMoves.Rows08640.maskMove157)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08816
end
