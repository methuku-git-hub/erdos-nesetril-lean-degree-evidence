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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09792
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08371 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1980613) 33554432, #[(⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08372, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28076, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28657, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32711, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32748, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29907, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33834, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34920, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35029, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37094, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37147, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37106, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37159, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34943, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35069, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37257, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37335, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37269, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37347, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37553, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37584, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35705, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37622, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37673, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37735, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37800, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-788693) 16777216, #[(⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1751, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08384, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove228), (EN.Certificate.SharedKeys.v10500, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10465, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11509, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove229), (EN.Certificate.SharedKeys.v11025, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove230), (EN.Certificate.SharedKeys.v14353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove231), (EN.Certificate.SharedKeys.v14751, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v14718, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15173, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove232), (EN.Certificate.SharedKeys.v11808, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15479, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15480, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove233), (EN.Certificate.SharedKeys.v15660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2299073) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03172, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06693, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove234), (EN.Certificate.SharedKeys.v08092, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11508, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10465, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11509, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove229), (EN.Certificate.SharedKeys.v13864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove230), (EN.Certificate.SharedKeys.v14353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12918, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove235), (EN.Certificate.SharedKeys.v14517, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14747, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15170, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14718, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15173, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove232), (EN.Certificate.SharedKeys.v15480, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove233), (EN.Certificate.SharedKeys.v15660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-781087) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03173, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove236), (EN.Certificate.SharedKeys.v06692, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08092, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10463, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11508, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10500, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11509, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove229), (EN.Certificate.SharedKeys.v13863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12917, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14517, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14714, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v15170, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14751, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v15173, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove232), (EN.Certificate.SharedKeys.v15479, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1341475) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08381, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10463, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10498, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11508, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v11025, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove230), (EN.Certificate.SharedKeys.v14353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14714, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14747, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15170, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11808, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15479, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15480, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove233), (EN.Certificate.SharedKeys.v15660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03166 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1124071) 33554432, #[(⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1788, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09176, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (EN.Certificate.SharedKeys.v12917, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v12918, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove235), (EN.Certificate.SharedKeys.v14517, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v11167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14714, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14747, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15170, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove231), (EN.Certificate.SharedKeys.v14751, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v14718, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15173, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove232), (EN.Certificate.SharedKeys.v11808, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15479, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15480, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove233), (EN.Certificate.SharedKeys.v15660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-990525) 33554432, #[(⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08384, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17704, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19237, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26224, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26240, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30372, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19274, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26326, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26332, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30595, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20902, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32713, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32731, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33837, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35028, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37527, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35072, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37338, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37346, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37587, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37679, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (780855) 67108864, #[(⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08383, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18474, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20366, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25790, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26224, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28924, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30372, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25874, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26326, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30463, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30595, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30535, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36873, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32713, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29910, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33837, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37095, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37500, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37527, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37260, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37338, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37556, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37587, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37621, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (643133) 33554432, #[(⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08382, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18479, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (EN.Certificate.SharedKeys.v19157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20366, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20863, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26240, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28924, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30372, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25879, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26332, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30463, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30595, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30542, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36873, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28667, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32731, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29910, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33837, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37103, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37500, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37527, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37268, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37346, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37556, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37587, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37628, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37679, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6540531) 67108864, #[(⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08381, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18850, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19237, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25790, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26224, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26240, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28924, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30372, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20834, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20902, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30535, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30542, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36873, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34919, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35028, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37095, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37103, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37500, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37527, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35703, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37621, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37628, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37679, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1157691) 33554432, #[(⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08380, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19274, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25874, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26326, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25879, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26332, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30463, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30595, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20834, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20902, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30535, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30542, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36873, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34946, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35072, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37260, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37338, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37268, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37346, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37556, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37587, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35703, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37621, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37628, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37679, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08378 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-866965) 67108864, #[(⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08379, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28078, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32713, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28667, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32731, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29910, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33837, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34919, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35028, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37095, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37103, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37156, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37500, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37527, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34946, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35072, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37260, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37338, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37268, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37346, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37556, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37587, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35703, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37621, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37628, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37679, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-812965) 16777216, #[(⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03185, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08391, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10472, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10549, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11515, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v11046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13943, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14358, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14712, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove237), (EN.Certificate.SharedKeys.v15166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11821, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15484, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15499, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove238), (EN.Certificate.SharedKeys.v15666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2569517) 33554432, #[(⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03194, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06700, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08098, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10472, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11515, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11559, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14358, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12897, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14514, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove239), (EN.Certificate.SharedKeys.v14712, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v15166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14838, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v15216, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove232), (EN.Certificate.SharedKeys.v15484, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-531455) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03189, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06726, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove147), (EN.Certificate.SharedKeys.v08098, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10549, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11515, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11559, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13943, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14358, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14514, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove239), (EN.Certificate.SharedKeys.v14744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove237), (EN.Certificate.SharedKeys.v15166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14767, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15216, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove232), (EN.Certificate.SharedKeys.v15499, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove238), (EN.Certificate.SharedKeys.v15666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5657273) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03184, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08461, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (EN.Certificate.SharedKeys.v10526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10568, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11559, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v11046, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13943, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14358, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove231), (EN.Certificate.SharedKeys.v14838, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14767, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15216, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove232), (EN.Certificate.SharedKeys.v11821, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15484, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15499, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove238), (EN.Certificate.SharedKeys.v15666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03182 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-616631) 67108864, #[(⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7166, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03183, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09123, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove240), (EN.Certificate.SharedKeys.v12897, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v12864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14514, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove239), (EN.Certificate.SharedKeys.v11148, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14712, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove237), (EN.Certificate.SharedKeys.v15166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove231), (EN.Certificate.SharedKeys.v14838, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14767, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove150), (EN.Certificate.SharedKeys.v15216, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove232), (EN.Certificate.SharedKeys.v11821, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15484, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove136), (EN.Certificate.SharedKeys.v15499, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove238), (EN.Certificate.SharedKeys.v15666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (190031) 8388608, #[(⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08391, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17705, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19240, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26226, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26241, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30373, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19271, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26324, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26331, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30594, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20904, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30677, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32529, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32714, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33838, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35030, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37337, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37586, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (19157) 16777216, #[(⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08390, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18475, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19152, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20367, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25792, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26226, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30373, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26324, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30462, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30594, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30538, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30677, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36874, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32714, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29911, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33838, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37501, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37259, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37337, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37555, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37586, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37623, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37737, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (40597) 67108864, #[(⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08389, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18486, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (EN.Certificate.SharedKeys.v19158, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20367, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26241, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30373, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25878, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26331, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30462, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30594, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36874, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29911, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33838, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37104, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37501, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37267, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37555, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37586, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37630, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37737, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6472425) 67108864, #[(⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08388, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18853, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19240, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25792, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26226, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26241, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28926, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30373, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20837, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20904, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30538, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30677, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36874, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34921, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35030, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37104, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37501, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35706, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37623, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37630, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37737, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-976973) 33554432, #[(⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08387, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18869, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19271, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26324, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25878, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26331, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30462, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30594, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20837, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20904, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30538, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30677, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36874, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34944, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37259, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37337, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37267, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37555, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37586, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35706, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37623, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37630, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37737, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08385 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2429635) 67108864, #[(⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28079, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32529, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28660, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32714, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29911, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33838, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34921, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35030, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37096, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37149, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37104, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37157, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37501, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34944, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35070, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37259, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37337, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37267, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37555, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37586, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35706, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37623, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37674, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37630, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37681, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37737, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2136859) 67108864, #[(⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03267, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08397, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (EN.Certificate.SharedKeys.v10661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11599, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v10975, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v14028, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14028, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14392, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11081, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v14786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15254, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v11775, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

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
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-12439) 1048576, #[(⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03271, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove220), (EN.Certificate.SharedKeys.v06808, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08135, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11598, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11599, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v14028, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14392, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v13026, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14782, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v15251, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v15254, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-12439) 1048576, #[(⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-116109) 33554432, #[(⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03268, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08395, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11598, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10975, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v14028, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14028, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14392, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11079, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14782, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v14782, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15251, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11775, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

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
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03265 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-719075) 33554432, #[(⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7166, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03266, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09145, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (EN.Certificate.SharedKeys.v13026, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v13026, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v11079, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14782, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v14782, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15251, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11081, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v14786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15254, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v11775, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15426, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15696, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-64393) 16777216, #[(⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08397, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17706, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19225, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30375, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19259, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26337, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26337, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30604, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20893, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32549, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32771, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32771, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33874, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35003, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37529, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35045, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37349, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37349, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37588, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35774, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-65285) 8388608, #[(⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08396, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove221), (EN.Certificate.SharedKeys.v18502, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19162, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20382, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25793, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28951, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30375, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25884, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26337, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30465, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30604, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36875, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32771, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29939, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33874, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37502, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37529, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37271, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37349, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37557, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37588, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37602, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37738, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-65285) 8388608, #[(⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-301387) 67108864, #[(⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08395, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18842, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19225, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25793, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25793, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28951, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30375, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20823, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20893, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36875, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34905, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35003, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37502, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37529, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35684, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35774, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37602, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37602, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37738, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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

end EN.Certificate.ReplayDegreeRows.Rows09936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (580911) 67108864, #[(⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08394, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19259, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25884, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26337, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25884, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26337, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30465, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30604, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20823, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20893, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30519, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30659, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36875, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36930, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35045, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37271, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37349, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37271, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37349, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37557, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37588, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35684, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35774, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37602, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37602, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37738, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08392 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (318785) 16777216, #[(⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08393, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28100, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32549, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32771, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32771, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29939, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33874, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34905, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35003, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37107, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37160, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37502, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37529, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34927, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35045, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37271, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37349, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37271, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37349, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37557, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37588, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35684, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35774, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37602, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37602, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37653, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37738, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37803, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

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
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (383259) 67108864, #[(⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08403, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17707, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19164, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19164, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20867, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19228, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30377, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19262, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32547, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32769, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32769, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35005, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37530, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35047, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37589, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35776, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37656, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37656, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1348967) 67108864, #[(⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08402, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove221), (EN.Certificate.SharedKeys.v18503, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19164, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20383, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20867, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25795, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28952, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30377, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25885, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30466, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36876, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28705, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32769, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29937, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37503, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37530, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37272, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37558, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37589, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37656, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1348967) 67108864, #[(⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (725263) 67108864, #[(⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08401, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18844, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19228, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25795, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25795, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28952, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30377, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20825, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36876, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34906, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35005, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37503, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37530, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35685, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35776, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37656, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37656, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-349823) 16777216, #[(⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112118, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08400, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18861, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19262, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25885, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25885, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26339, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30466, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20825, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20895, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30522, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36876, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36931, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35047, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37272, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37272, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37558, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37589, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35685, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35776, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37656, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37656, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08398 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1156215) 67108864, #[(⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111983, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111991, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112118, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08399, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28097, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32547, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28705, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32769, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28705, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32769, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29937, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33872, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34906, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35005, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37108, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37161, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37503, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37530, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34928, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35047, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37272, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37272, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37350, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37558, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37589, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35685, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35776, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37656, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37605, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37656, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37739, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37804, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (211969) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03202, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08410, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (EN.Certificate.SharedKeys.v10507, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11567, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v10981, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13877, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13988, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14364, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11114, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14800, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v14825, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15236, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v11780, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-282347) 33554432, #[(⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03214, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06706, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08103, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10449, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11521, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10507, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11567, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13877, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14364, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12924, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14521, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14697, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14800, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v15236, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-385595) 33554432, #[(⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03209, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06789, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove147), (EN.Certificate.SharedKeys.v08103, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11521, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10675, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11567, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13988, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14364, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v13019, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14521, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v14729, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14825, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15236, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v15438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-122567) 33554432, #[(⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03205, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08353, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10449, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10631, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11521, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10981, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13877, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v13988, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14364, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14697, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v14729, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11780, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03200 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1632503) 67108864, #[(⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03201, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09151, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (EN.Certificate.SharedKeys.v12924, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v13019, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14521, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove144), (EN.Certificate.SharedKeys.v11086, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14697, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove218), (EN.Certificate.SharedKeys.v14729, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15184, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11114, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14800, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove224), (EN.Certificate.SharedKeys.v14825, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15236, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove146), (EN.Certificate.SharedKeys.v11780, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15438, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-324853) 67108864, #[(⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08410, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17708, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20868, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19229, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26231, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26234, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30378, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19265, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26341, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20896, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32538, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32757, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37355, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37357, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37593, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35779, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-31191) 4194304, #[(⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08409, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18480, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20374, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20868, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26231, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28936, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30378, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25887, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26341, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30523, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36880, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37111, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37506, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37277, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37355, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37562, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37593, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37610, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37740, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-354239) 67108864, #[(⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08408, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18504, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (EN.Certificate.SharedKeys.v19168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20374, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20868, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26234, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28936, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30378, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25891, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36880, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28698, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32757, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37113, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37506, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37279, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37357, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37562, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37593, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37611, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37740, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows09952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (316643) 67108864, #[(⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08407, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18843, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove241), (EN.Certificate.SharedKeys.v19229, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25796, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26231, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25799, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26234, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28936, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30378, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20826, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20896, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30523, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36880, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34907, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove242), (EN.Certificate.SharedKeys.v35008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37111, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37113, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37506, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35688, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35779, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37610, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37611, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37740, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-109127) 16777216, #[(⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08406, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18864, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19265, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25887, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26341, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25891, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26345, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30468, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30608, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20826, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20896, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30523, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30525, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36880, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36935, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34932, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37277, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37355, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37279, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37357, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37562, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37593, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35688, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35779, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37610, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37611, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37740, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08404 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1078817) 67108864, #[(⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08405, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28089, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32538, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28672, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32736, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28698, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32757, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29929, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33859, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34907, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove242), (EN.Certificate.SharedKeys.v35008, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37111, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove197), (EN.Certificate.SharedKeys.v37165, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37113, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37167, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37506, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove198), (EN.Certificate.SharedKeys.v37533, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34932, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35051, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37277, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37355, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37279, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37357, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37562, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37593, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35688, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35779, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37610, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37661, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37611, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37662, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37740, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37805, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-902029) 16777216, #[(⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1751, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03251, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08417, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove151), (EN.Certificate.SharedKeys.v10556, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v10682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v10994, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13955, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14015, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11101, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14757, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14811, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v11786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15445, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15450, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-355759) 33554432, #[(⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03259, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06738, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove139), (EN.Certificate.SharedKeys.v08130, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10554, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v11591, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10556, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove141), (EN.Certificate.SharedKeys.v11592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v13955, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v14528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove227), (EN.Certificate.SharedKeys.v14753, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v15227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14757, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v15230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v15445, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1678183) 67108864, #[(⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 766, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03255, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v06802, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove147), (EN.Certificate.SharedKeys.v08130, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove140), (EN.Certificate.SharedKeys.v10680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11591, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10682, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove148), (EN.Certificate.SharedKeys.v11592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove142), (EN.Certificate.SharedKeys.v14015, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v12981, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove227), (EN.Certificate.SharedKeys.v14807, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v14811, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v15450, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4955481) 67108864, #[(⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03252, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v08414, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove123), (EN.Certificate.SharedKeys.v10554, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove124), (EN.Certificate.SharedKeys.v10680, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove125), (EN.Certificate.SharedKeys.v11591, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove126), (EN.Certificate.SharedKeys.v10994, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove127), (EN.Certificate.SharedKeys.v13955, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove128), (EN.Certificate.SharedKeys.v14015, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove129), (EN.Certificate.SharedKeys.v14386, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove130), (EN.Certificate.SharedKeys.v11099, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14753, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14807, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15445, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15450, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03249 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-562047) 67108864, #[(⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8157, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8157, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 8159, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03250, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove122), (EN.Certificate.SharedKeys.v09109, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove153), (EN.Certificate.SharedKeys.v12870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove143), (EN.Certificate.SharedKeys.v12981, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove149), (EN.Certificate.SharedKeys.v14528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove227), (EN.Certificate.SharedKeys.v11099, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove131), (EN.Certificate.SharedKeys.v14753, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove132), (EN.Certificate.SharedKeys.v14807, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove133), (EN.Certificate.SharedKeys.v15227, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove134), (EN.Certificate.SharedKeys.v11101, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove152), (EN.Certificate.SharedKeys.v14757, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove145), (EN.Certificate.SharedKeys.v14811, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove225), (EN.Certificate.SharedKeys.v15230, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove226), (EN.Certificate.SharedKeys.v11786, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove135), (EN.Certificate.SharedKeys.v15445, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove219), (EN.Certificate.SharedKeys.v15450, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove137), (EN.Certificate.SharedKeys.v15690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove138)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-856803) 67108864, #[(⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08417, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17709, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19231, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26236, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30380, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19263, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26340, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26343, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30607, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20897, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36936, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32543, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32762, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35009, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37534, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35050, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37354, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35781, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37806, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-759653) 67108864, #[(⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08416, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18487, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20380, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28948, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30380, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25886, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26340, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30467, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30607, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36881, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36936, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28687, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29934, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37112, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37507, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37534, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37276, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37354, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37561, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37612, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37741, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37806, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-238719) 16777216, #[(⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08415, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18505, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove203), (EN.Certificate.SharedKeys.v19169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20380, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20870, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26236, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28948, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30380, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25889, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26343, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30467, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30607, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36881, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36936, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28702, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32762, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29934, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37114, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37507, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37534, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37278, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37561, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37613, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37741, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37806, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1438195) 67108864, #[(⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7085, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08414, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18845, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove211), (EN.Certificate.SharedKeys.v19231, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v25797, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26232, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v25801, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove204), (EN.Certificate.SharedKeys.v26236, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v28948, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30380, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v20828, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20897, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36881, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36936, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34908, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35009, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37112, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37114, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37507, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37534, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35781, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37612, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37613, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37741, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37806, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-939497) 33554432, #[(⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7086, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08413, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v18862, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove215), (EN.Certificate.SharedKeys.v19263, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v25886, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26340, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v25889, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove205), (EN.Certificate.SharedKeys.v26343, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30467, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30607, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20828, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove212), (EN.Certificate.SharedKeys.v20897, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30526, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30665, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30528, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove206), (EN.Certificate.SharedKeys.v30666, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36881, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36936, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v34931, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35050, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37276, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37354, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37278, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37561, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35781, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37612, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37613, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37741, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37806, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08411 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (468413) 16777216, #[(⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44460, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08412, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v28094, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove217), (EN.Certificate.SharedKeys.v32543, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v28687, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32744, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v28702, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove207), (EN.Certificate.SharedKeys.v32762, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v29934, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33865, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v34908, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove213), (EN.Certificate.SharedKeys.v35009, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37112, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37166, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37114, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove208), (EN.Certificate.SharedKeys.v37168, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37507, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37534, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v34931, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove216), (EN.Certificate.SharedKeys.v35050, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37276, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37354, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37278, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove209), (EN.Certificate.SharedKeys.v37356, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37561, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37592, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35690, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove214), (EN.Certificate.SharedKeys.v35781, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37612, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37663, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37613, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove210), (EN.Certificate.SharedKeys.v37664, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37741, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37806, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-10117) 4194304, #[(⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15293, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48886, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08423, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove154), (EN.Certificate.SharedKeys.v17710, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove155), (EN.Certificate.SharedKeys.v19177, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v19177, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove157), (EN.Certificate.SharedKeys.v20871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v19246, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove159), (EN.Certificate.SharedKeys.v26254, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v26254, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove161), (EN.Certificate.SharedKeys.v30382, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v19280, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove163), (EN.Certificate.SharedKeys.v26354, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v26354, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove165), (EN.Certificate.SharedKeys.v30610, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v20905, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove167), (EN.Certificate.SharedKeys.v30686, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v30686, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove169), (EN.Certificate.SharedKeys.v36937, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v32545, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove171), (EN.Certificate.SharedKeys.v32768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v32768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove173), (EN.Certificate.SharedKeys.v33871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v35018, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove175), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove177), (EN.Certificate.SharedKeys.v37535, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v35060, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove179), (EN.Certificate.SharedKeys.v37358, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37358, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove181), (EN.Certificate.SharedKeys.v37594, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v35791, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove183), (EN.Certificate.SharedKeys.v37683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove185), (EN.Certificate.SharedKeys.v37807, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-476239) 67108864, #[(⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15279, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08422, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove221), (EN.Certificate.SharedKeys.v18506, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove187), (EN.Certificate.SharedKeys.v19177, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove156), (EN.Certificate.SharedKeys.v20384, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove188), (EN.Certificate.SharedKeys.v20871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove158), (EN.Certificate.SharedKeys.v25810, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove189), (EN.Certificate.SharedKeys.v26254, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove160), (EN.Certificate.SharedKeys.v28954, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove190), (EN.Certificate.SharedKeys.v30382, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove162), (EN.Certificate.SharedKeys.v25892, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove191), (EN.Certificate.SharedKeys.v26354, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove164), (EN.Certificate.SharedKeys.v30470, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove192), (EN.Certificate.SharedKeys.v30610, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove166), (EN.Certificate.SharedKeys.v30549, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove193), (EN.Certificate.SharedKeys.v30686, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove168), (EN.Certificate.SharedKeys.v36882, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove194), (EN.Certificate.SharedKeys.v36937, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove170), (EN.Certificate.SharedKeys.v28703, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove195), (EN.Certificate.SharedKeys.v32768, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove172), (EN.Certificate.SharedKeys.v29936, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove196), (EN.Certificate.SharedKeys.v33871, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove174), (EN.Certificate.SharedKeys.v37115, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove222), (EN.Certificate.SharedKeys.v37169, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove176), (EN.Certificate.SharedKeys.v37508, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove223), (EN.Certificate.SharedKeys.v37535, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove178), (EN.Certificate.SharedKeys.v37280, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove199), (EN.Certificate.SharedKeys.v37358, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove180), (EN.Certificate.SharedKeys.v37563, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove200), (EN.Certificate.SharedKeys.v37594, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove182), (EN.Certificate.SharedKeys.v37632, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove201), (EN.Certificate.SharedKeys.v37683, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove184), (EN.Certificate.SharedKeys.v37742, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove202), (EN.Certificate.SharedKeys.v37807, EN.Certificate.ReplayDegreeMaskMoves.Rows09792.maskMove186)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09968
end
