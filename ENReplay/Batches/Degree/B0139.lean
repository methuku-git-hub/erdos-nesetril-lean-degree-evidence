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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08832
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07479 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (53601) 67108864, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07480, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove217), (EN.Certificate.SharedKeys.v22489, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove218), (EN.Certificate.SharedKeys.v24802, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v24806, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25334, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v22816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26666, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28958, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29678, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove230), (EN.Certificate.SharedKeys.v29756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29759, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33229, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33232, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v30308, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34865, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34867, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35165, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30638, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35642, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35644, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35865, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35895, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35937, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35939, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35984, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36019, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36071, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36073, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (53601) 67108864, #[(⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-373499) 33554432, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01771, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v04379, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove129), (EN.Certificate.SharedKeys.v04470, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove130), (EN.Certificate.SharedKeys.v07874, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v08142, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v07886, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11269, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11618, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v07889, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v08150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove138), (EN.Certificate.SharedKeys.v11270, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11619, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11626, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11842, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11913, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-12163) 1048576, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01767, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v04390, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove224), (EN.Certificate.SharedKeys.v04470, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove130), (EN.Certificate.SharedKeys.v07893, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08142, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v07899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11282, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11618, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v07902, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove147), (EN.Certificate.SharedKeys.v08150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove138), (EN.Certificate.SharedKeys.v11283, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11619, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11290, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11626, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11848, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11913, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-738759) 67108864, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07489, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove146), (EN.Certificate.SharedKeys.v07889, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v07902, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove147), (EN.Certificate.SharedKeys.v08150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove138), (EN.Certificate.SharedKeys.v10978, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11270, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11283, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11619, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v10985, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (EN.Certificate.SharedKeys.v11277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11290, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11626, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11777, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11842, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11848, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11913, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-447277) 67108864, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07480, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (EN.Certificate.SharedKeys.v07874, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v07893, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08142, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v10977, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11269, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11282, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11618, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v10978, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11270, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11283, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11619, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11777, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11842, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11848, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11913, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01760 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-706937) 67108864, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01762, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07486, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove227), (EN.Certificate.SharedKeys.v07886, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v07899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v10977, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11269, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11282, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11618, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v10985, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (EN.Certificate.SharedKeys.v11277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11290, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11626, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11777, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11842, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11848, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11913, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-400751) 67108864, #[(⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07491, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17082, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (EN.Certificate.SharedKeys.v17529, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19493, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v20388, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20239, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20673, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23731, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23934, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24803, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v25335, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26691, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v28960, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29757, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29945, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33230, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33880, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24805, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v25336, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26693, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v28961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29758, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29946, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33231, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33881, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v35166, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35643, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35938, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35985, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36072, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-910165) 67108864, #[(⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07490, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17085, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove228), (EN.Certificate.SharedKeys.v17529, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19495, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20388, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20241, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20673, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23733, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23934, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24807, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25335, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26694, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28960, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29760, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29945, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33233, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33880, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24808, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (EN.Certificate.SharedKeys.v25336, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26695, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29946, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33234, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33881, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34868, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35166, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35645, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35985, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36074, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (485799) 67108864, #[(⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07489, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17762, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (EN.Certificate.SharedKeys.v19493, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v19495, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20388, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v23629, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23731, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23733, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23934, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v22833, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26691, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26694, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28960, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v33121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33230, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33233, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33880, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v22840, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26693, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26695, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v33122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33231, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33234, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33881, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30654, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35643, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35645, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v36020, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36072, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36074, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (179675) 67108864, #[(⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07488, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v20015, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (EN.Certificate.SharedKeys.v20239, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20241, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20673, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23629, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23731, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23733, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23934, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v29678, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (EN.Certificate.SharedKeys.v29757, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29760, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29945, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33230, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33233, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33880, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v29679, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove213), (EN.Certificate.SharedKeys.v29758, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29946, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33231, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33234, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33881, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v35896, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35938, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35985, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36020, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36072, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36074, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (160143) 33554432, #[(⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07487, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v22489, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove232), (EN.Certificate.SharedKeys.v24803, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v24807, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25335, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v22833, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26691, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26694, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28960, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29678, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (EN.Certificate.SharedKeys.v29757, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29760, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29945, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33230, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33233, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33880, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v30319, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34868, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35166, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30654, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35643, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35645, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35896, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35938, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35985, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36020, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36072, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36074, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07485 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (14613) 8388608, #[(⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07486, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v22497, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove233), (EN.Certificate.SharedKeys.v24805, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v24808, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (EN.Certificate.SharedKeys.v25336, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v22840, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26693, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26695, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29679, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove213), (EN.Certificate.SharedKeys.v29758, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29946, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33231, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33234, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33881, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30319, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34868, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35166, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30654, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35643, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35645, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35896, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35938, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35985, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36020, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36072, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36074, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-862983) 67108864, #[(⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07496, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove159), (EN.Certificate.SharedKeys.v17086, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (EN.Certificate.SharedKeys.v17530, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19488, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v20390, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20242, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20674, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23735, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24809, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v25337, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v28963, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33885, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24809, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v25337, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v28963, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33885, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v35168, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35648, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35869, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35986, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36075, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-862983) 67108864, #[(⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (108081) 33554432, #[(⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07495, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17759, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (EN.Certificate.SharedKeys.v19488, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v19488, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20390, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v23630, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23735, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23735, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v22828, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28963, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v33126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33885, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v22828, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28963, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v33126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33885, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30647, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35648, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35648, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35869, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v36021, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36075, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36075, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (161413) 16777216, #[(⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07494, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v20016, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (EN.Certificate.SharedKeys.v20242, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20242, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20674, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23630, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23735, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23735, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23936, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v29681, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (EN.Certificate.SharedKeys.v29764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33885, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v29681, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove213), (EN.Certificate.SharedKeys.v29764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33885, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v35897, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35986, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36021, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36075, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36075, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07492 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-216081) 67108864, #[(⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07493, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove217), (EN.Certificate.SharedKeys.v22494, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove218), (EN.Certificate.SharedKeys.v24809, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v24809, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25337, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v22828, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28963, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29681, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (EN.Certificate.SharedKeys.v29764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29764, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33238, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33885, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v30312, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35168, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30647, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35648, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35648, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35869, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35897, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35941, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35986, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36021, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36075, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36075, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-216081) 67108864, #[(⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (147327) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01788, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v04397, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove129), (EN.Certificate.SharedKeys.v04476, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (EN.Certificate.SharedKeys.v07914, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v08160, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v07983, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08199, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11343, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v07983, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v08199, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11343, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11396, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11861, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1260415) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01784, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v04439, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove224), (EN.Certificate.SharedKeys.v04476, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (EN.Certificate.SharedKeys.v08025, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08160, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v08043, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08199, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11424, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v08043, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove147), (EN.Certificate.SharedKeys.v08199, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11424, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11456, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-795845) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01781, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07500, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (EN.Certificate.SharedKeys.v07914, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v08025, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08160, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v10998, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11343, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11424, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v10998, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11343, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11424, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11789, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11861, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01779 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (412677) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01780, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove226), (EN.Certificate.SharedKeys.v07530, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove227), (EN.Certificate.SharedKeys.v07983, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08043, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08199, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v10998, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11343, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11424, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v11048, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (EN.Certificate.SharedKeys.v11396, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11456, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11733, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11789, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11861, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11884, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (412677) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6373) 67108864, #[(⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07502, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17087, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (EN.Certificate.SharedKeys.v17531, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19466, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v20391, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20244, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20675, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23737, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23937, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24811, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v25339, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26652, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29775, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33250, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24811, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v25339, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26652, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29775, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33250, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34878, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35649, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35987, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36076, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36129, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1563885) 67108864, #[(⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07501, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove228), (EN.Certificate.SharedKeys.v17531, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19474, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20391, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20264, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20675, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23760, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23937, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24841, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25339, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26663, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29799, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24841, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (EN.Certificate.SharedKeys.v25339, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26663, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29799, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34892, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35953, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35987, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36087, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36129, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-469849) 67108864, #[(⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07500, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17751, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (EN.Certificate.SharedKeys.v19466, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v19474, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20391, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v23632, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23737, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23760, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23937, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v22809, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26652, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26663, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v33127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33250, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v22809, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26652, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26663, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v33127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33250, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30631, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35649, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v36022, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36076, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36087, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36129, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (608165) 67108864, #[(⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07499, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v20018, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (EN.Certificate.SharedKeys.v20244, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20264, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20675, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23632, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23737, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23760, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23937, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v29682, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove230), (EN.Certificate.SharedKeys.v29775, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29799, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33250, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v29682, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove231), (EN.Certificate.SharedKeys.v29775, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29799, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33250, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v35898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35953, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35987, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36022, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36076, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36087, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36129, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07497 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-75549) 67108864, #[(⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07498, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove217), (EN.Certificate.SharedKeys.v22483, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove218), (EN.Certificate.SharedKeys.v24811, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v24841, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25339, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v22809, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26652, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26663, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29682, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove230), (EN.Certificate.SharedKeys.v29775, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29799, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29961, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33250, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33277, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v30302, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34878, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34892, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35177, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30631, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35649, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35660, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35870, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35898, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35953, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35987, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36022, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36076, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36087, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36129, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-75549) 67108864, #[(⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (925199) 67108864, #[(⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01804, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v04403, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove129), (EN.Certificate.SharedKeys.v04481, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (EN.Certificate.SharedKeys.v07925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v08170, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v07927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08172, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11349, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11689, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v07989, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v08204, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11356, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11696, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (87235) 16777216, #[(⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01800, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v04445, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove224), (EN.Certificate.SharedKeys.v04481, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (EN.Certificate.SharedKeys.v08030, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08170, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v08032, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08172, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11430, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11689, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v08049, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove147), (EN.Certificate.SharedKeys.v08204, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11435, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11437, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11696, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11890, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (296711) 33554432, #[(⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01796, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07507, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove227), (EN.Certificate.SharedKeys.v07927, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08032, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08172, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11004, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11349, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11430, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11689, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v11011, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (EN.Certificate.SharedKeys.v11356, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11437, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11696, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11890, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1266651) 67108864, #[(⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01797, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07505, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (EN.Certificate.SharedKeys.v07925, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v08030, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08170, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v11004, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11349, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11430, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11689, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v11009, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11435, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11890, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01794 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-137623) 16777216, #[(⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01795, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07536, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove146), (EN.Certificate.SharedKeys.v07989, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v08049, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove147), (EN.Certificate.SharedKeys.v08204, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11009, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11435, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11694, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11011, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (EN.Certificate.SharedKeys.v11356, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11437, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11696, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11795, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11866, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11890, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11930, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1167435) 67108864, #[(⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07509, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17088, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (EN.Certificate.SharedKeys.v17532, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19471, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v20393, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20246, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20677, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23739, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23939, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24812, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v25340, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26657, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v28967, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29776, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29962, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33251, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24814, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v25341, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26659, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v28968, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29777, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29963, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33252, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35943, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35988, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36077, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2695215) 67108864, #[(⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07508, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove228), (EN.Certificate.SharedKeys.v17532, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19480, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20393, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20265, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20677, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23939, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24842, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25340, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26670, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28967, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29800, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29962, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33278, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24843, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (EN.Certificate.SharedKeys.v25341, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26671, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28968, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29801, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29963, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33279, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34893, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35661, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35954, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35988, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36088, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-43733) 1048576, #[(⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07507, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17755, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (EN.Certificate.SharedKeys.v19471, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v19480, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20393, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v23633, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23739, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23939, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v22813, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26657, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26670, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28967, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v33128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33251, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33278, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v22817, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26659, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26671, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28968, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v33129, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33252, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33279, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35661, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v36023, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36077, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36088, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4051) 1048576, #[(⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07506, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v20019, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (EN.Certificate.SharedKeys.v20246, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20265, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20677, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23633, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23739, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23761, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23939, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v29683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (EN.Certificate.SharedKeys.v29776, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29800, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29962, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33251, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33278, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v29684, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove231), (EN.Certificate.SharedKeys.v29777, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29801, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29963, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33129, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33252, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33279, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v35899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35943, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35954, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35988, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36023, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36077, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36088, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-915377) 67108864, #[(⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07505, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v22486, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove218), (EN.Certificate.SharedKeys.v24812, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v24842, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25340, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v22813, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26657, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26670, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28967, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29683, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (EN.Certificate.SharedKeys.v29776, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29800, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29962, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33251, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33278, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v30305, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34893, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35661, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35943, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35954, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35988, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36023, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36077, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36088, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07503 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-81471) 2097152, #[(⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07504, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v22490, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove233), (EN.Certificate.SharedKeys.v24814, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v24843, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (EN.Certificate.SharedKeys.v25341, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v22817, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26659, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26671, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28968, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29684, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove231), (EN.Certificate.SharedKeys.v29777, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29801, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29963, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33129, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33252, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33279, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30305, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34893, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30635, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35650, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35661, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35899, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35943, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35954, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35988, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36023, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36077, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36088, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01811 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-551485) 33554432, #[(⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove128), (EN.Certificate.SharedKeys.v04415, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove129), (EN.Certificate.SharedKeys.v04486, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (EN.Certificate.SharedKeys.v07933, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v08178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v08003, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08210, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11703, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v08003, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v08210, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11703, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11409, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11739, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11935, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-551485) 33554432, #[(⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01811 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-79187) 67108864, #[(⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -4), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01813, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07513, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (EN.Certificate.SharedKeys.v07933, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v07933, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v11018, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11703, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v11018, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11703, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11801, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11935, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01811 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2010073) 67108864, #[(⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01812, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove226), (EN.Certificate.SharedKeys.v07543, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove227), (EN.Certificate.SharedKeys.v08003, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08003, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08210, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove134), (EN.Certificate.SharedKeys.v11018, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11363, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove158), (EN.Certificate.SharedKeys.v11703, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v11054, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove150), (EN.Certificate.SharedKeys.v11409, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11409, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11739, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove142), (EN.Certificate.SharedKeys.v11801, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11871, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove153), (EN.Certificate.SharedKeys.v11935, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2010073) 67108864, #[(⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-131807) 67108864, #[(⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07514, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove159), (EN.Certificate.SharedKeys.v17090, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (EN.Certificate.SharedKeys.v17533, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19467, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v20394, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20247, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20678, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v25342, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v28969, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29964, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v25342, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v28969, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29964, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34880, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v35179, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35651, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35872, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35989, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36078, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-131807) 67108864, #[(⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (353795) 67108864, #[(⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07513, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17752, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (EN.Certificate.SharedKeys.v19467, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v19467, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20394, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v23634, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v22810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28969, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v33130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v22810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28969, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v33130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30632, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35651, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35651, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35872, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v36024, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36078, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36078, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1875205) 67108864, #[(⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44923, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07512, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v20020, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (EN.Certificate.SharedKeys.v20247, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20247, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20678, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23634, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23740, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v29685, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove230), (EN.Certificate.SharedKeys.v29778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29964, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v29685, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove231), (EN.Certificate.SharedKeys.v29778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29964, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v35900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35989, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36024, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36078, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36078, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07510 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-423731) 16777216, #[(⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07511, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove217), (EN.Certificate.SharedKeys.v22484, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove218), (EN.Certificate.SharedKeys.v24815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v24815, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25342, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v22810, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28969, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29685, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove230), (EN.Certificate.SharedKeys.v29778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29778, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29964, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33253, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v30303, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34880, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34880, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35179, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30632, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35651, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35651, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35872, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35900, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35989, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36024, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36078, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36078, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-423731) 16777216, #[(⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4497149) 67108864, #[(⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01828, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v04422, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove234), (EN.Certificate.SharedKeys.v04490, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (EN.Certificate.SharedKeys.v07996, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v07940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08188, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove235), (EN.Certificate.SharedKeys.v11370, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove236), (EN.Certificate.SharedKeys.v11708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v08010, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove237), (EN.Certificate.SharedKeys.v08214, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11402, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11712, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11377, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11714, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove238), (EN.Certificate.SharedKeys.v11878, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove239), (EN.Certificate.SharedKeys.v11940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-803139) 33554432, #[(⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 511, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01829, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove240), (EN.Certificate.SharedKeys.v04421, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove129), (EN.Certificate.SharedKeys.v04490, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove222), (EN.Certificate.SharedKeys.v07938, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v08186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v07998, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v08188, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove235), (EN.Certificate.SharedKeys.v11369, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v08009, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v08214, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11375, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11712, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11404, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11714, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove238), (EN.Certificate.SharedKeys.v11877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-665473) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01824, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07519, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove241), (EN.Certificate.SharedKeys.v07998, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove133), (EN.Certificate.SharedKeys.v07940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove225), (EN.Certificate.SharedKeys.v08188, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove235), (EN.Certificate.SharedKeys.v11023, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11369, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11370, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove236), (EN.Certificate.SharedKeys.v11708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v11029, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove242), (EN.Certificate.SharedKeys.v11404, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11377, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11714, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove238), (EN.Certificate.SharedKeys.v11806, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11878, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove239), (EN.Certificate.SharedKeys.v11940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2815035) 67108864, #[(⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01825, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07517, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove155), (EN.Certificate.SharedKeys.v07938, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove131), (EN.Certificate.SharedKeys.v07996, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove156), (EN.Certificate.SharedKeys.v08186, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove132), (EN.Certificate.SharedKeys.v11023, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove157), (EN.Certificate.SharedKeys.v11369, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove135), (EN.Certificate.SharedKeys.v11370, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove236), (EN.Certificate.SharedKeys.v11708, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove136), (EN.Certificate.SharedKeys.v11027, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11375, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11402, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11712, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11806, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11878, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove239), (EN.Certificate.SharedKeys.v11940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01822 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-752129) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01823, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove145), (EN.Certificate.SharedKeys.v07548, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove146), (EN.Certificate.SharedKeys.v08009, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove137), (EN.Certificate.SharedKeys.v08010, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove237), (EN.Certificate.SharedKeys.v08214, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove223), (EN.Certificate.SharedKeys.v11027, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove148), (EN.Certificate.SharedKeys.v11375, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove139), (EN.Certificate.SharedKeys.v11402, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove149), (EN.Certificate.SharedKeys.v11712, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove140), (EN.Certificate.SharedKeys.v11029, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove242), (EN.Certificate.SharedKeys.v11404, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove141), (EN.Certificate.SharedKeys.v11377, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove151), (EN.Certificate.SharedKeys.v11714, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove238), (EN.Certificate.SharedKeys.v11806, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove152), (EN.Certificate.SharedKeys.v11877, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove143), (EN.Certificate.SharedKeys.v11878, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove239), (EN.Certificate.SharedKeys.v11940, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove144)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-723405) 16777216, #[(⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07521, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17091, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (EN.Certificate.SharedKeys.v17534, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19473, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v20396, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20248, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20680, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23741, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v25343, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26660, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v28971, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29779, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33254, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33902, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24817, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v25344, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26661, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v28972, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29780, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29966, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33255, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33903, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34881, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v35180, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35652, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35873, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35945, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35990, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36079, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1025255) 16777216, #[(⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07520, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17096, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove228), (EN.Certificate.SharedKeys.v17534, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19478, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20396, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20259, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20680, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24823, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25343, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28971, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29786, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33262, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33902, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24836, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (EN.Certificate.SharedKeys.v25344, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28972, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29793, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29966, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33270, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33903, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34886, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35180, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35873, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35990, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36083, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (570485) 67108864, #[(⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07519, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17756, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (EN.Certificate.SharedKeys.v19473, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v19478, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (EN.Certificate.SharedKeys.v20396, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v23635, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23741, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v22814, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26660, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28971, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v33131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33254, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33262, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33902, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v22818, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26661, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28972, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v33132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33255, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33270, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33903, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30636, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35652, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35873, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v36025, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36079, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36083, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5182017) 67108864, #[(⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07518, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v20021, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (EN.Certificate.SharedKeys.v20248, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20259, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (EN.Certificate.SharedKeys.v20680, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23635, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (EN.Certificate.SharedKeys.v23741, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23754, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (EN.Certificate.SharedKeys.v23942, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v29686, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove230), (EN.Certificate.SharedKeys.v29779, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29786, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33254, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33262, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33902, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v29687, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove231), (EN.Certificate.SharedKeys.v29780, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29793, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29966, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33255, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33270, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33903, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v35901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35945, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35990, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36025, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36079, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36083, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1401937) 67108864, #[(⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07517, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v22487, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove218), (EN.Certificate.SharedKeys.v24816, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v24823, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (EN.Certificate.SharedKeys.v25343, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v22814, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (EN.Certificate.SharedKeys.v26660, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v26667, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (EN.Certificate.SharedKeys.v28971, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29686, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove230), (EN.Certificate.SharedKeys.v29779, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29786, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (EN.Certificate.SharedKeys.v29965, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (EN.Certificate.SharedKeys.v33254, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33262, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (EN.Certificate.SharedKeys.v33902, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v30306, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34881, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34886, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35180, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30636, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35652, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35873, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35945, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35990, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36025, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36079, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36083, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07515 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1855859) 67108864, #[(⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07516, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v22491, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove233), (EN.Certificate.SharedKeys.v24817, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v24836, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (EN.Certificate.SharedKeys.v25344, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v22818, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (EN.Certificate.SharedKeys.v26661, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v26669, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (EN.Certificate.SharedKeys.v28972, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29687, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove231), (EN.Certificate.SharedKeys.v29780, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29793, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (EN.Certificate.SharedKeys.v29966, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (EN.Certificate.SharedKeys.v33255, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33270, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (EN.Certificate.SharedKeys.v33903, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v30306, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (EN.Certificate.SharedKeys.v34881, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v34886, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (EN.Certificate.SharedKeys.v35180, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v30636, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (EN.Certificate.SharedKeys.v35652, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35656, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (EN.Certificate.SharedKeys.v35873, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35901, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (EN.Certificate.SharedKeys.v35945, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35949, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (EN.Certificate.SharedKeys.v35990, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36025, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (EN.Certificate.SharedKeys.v36079, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36083, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (EN.Certificate.SharedKeys.v36132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨955, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07522 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-795301) 33554432, #[(⟨6, 955, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07527, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (EN.Certificate.SharedKeys.v17092, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (EN.Certificate.SharedKeys.v17535, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (EN.Certificate.SharedKeys.v19469, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (EN.Certificate.SharedKeys.v20398, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (EN.Certificate.SharedKeys.v20249, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (EN.Certificate.SharedKeys.v20681, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (EN.Certificate.SharedKeys.v23743, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (EN.Certificate.SharedKeys.v23944, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (EN.Certificate.SharedKeys.v24818, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (EN.Certificate.SharedKeys.v25345, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (EN.Certificate.SharedKeys.v26655, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (EN.Certificate.SharedKeys.v28974, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (EN.Certificate.SharedKeys.v29783, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (EN.Certificate.SharedKeys.v29969, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (EN.Certificate.SharedKeys.v33259, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (EN.Certificate.SharedKeys.v33907, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (EN.Certificate.SharedKeys.v24818, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (EN.Certificate.SharedKeys.v25345, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (EN.Certificate.SharedKeys.v26655, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (EN.Certificate.SharedKeys.v28974, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (EN.Certificate.SharedKeys.v29783, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (EN.Certificate.SharedKeys.v29969, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (EN.Certificate.SharedKeys.v33259, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (EN.Certificate.SharedKeys.v33907, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (EN.Certificate.SharedKeys.v34883, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (EN.Certificate.SharedKeys.v35653, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (EN.Certificate.SharedKeys.v35874, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (EN.Certificate.SharedKeys.v35946, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (EN.Certificate.SharedKeys.v35991, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (EN.Certificate.SharedKeys.v36080, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (EN.Certificate.SharedKeys.v36133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08944
end
