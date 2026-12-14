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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows07872
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03318 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-207311) 16777216, #[(⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03319, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v12040, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove134), (EN.Certificate.SharedKeys.v13150, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v13211, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14547, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove114), (EN.Certificate.SharedKeys.v13989, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14925, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v13989, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v14905, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v14925, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15439, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15544, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15721, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1134559) 33554432, #[(⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06829, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v16643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove136), (EN.Certificate.SharedKeys.v17420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v18795, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v18795, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23121, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23450, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v22436, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24432, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31249, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25273, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29574, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29574, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31596, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31994, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32478, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v33029, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34645, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-230201) 67108864, #[(⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06828, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v17256, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove168), (EN.Certificate.SharedKeys.v17420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v19663, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v19663, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23372, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23450, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v24365, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24432, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v27120, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v27120, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v31187, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31249, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25454, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v29417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29574, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v29417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29574, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31932, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31994, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32960, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33029, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v34198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34645, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-36267) 4194304, #[(⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06827, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove184), (EN.Certificate.SharedKeys.v18569, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove185), (EN.Certificate.SharedKeys.v18795, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19663, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v22845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23121, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23372, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23450, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26228, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27120, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v30661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31187, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31249, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28713, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29574, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v31544, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31596, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31932, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31994, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33665, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34462, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34645, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-36267) 4194304, #[(⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-432541) 67108864, #[(⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06826, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v21990, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove193), (EN.Certificate.SharedKeys.v22436, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24365, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24432, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v26228, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27120, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26228, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26385, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27120, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27241, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30661, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30713, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31187, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31249, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v32420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32478, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32960, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33029, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33665, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33665, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34462, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34645, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06824 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-288429) 33554432, #[(⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06825, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v25089, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove197), (EN.Certificate.SharedKeys.v25273, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25454, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25532, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28713, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29574, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28713, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29417, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29574, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31544, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31596, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31932, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31994, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32478, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32960, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33029, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33665, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33665, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33756, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34198, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34303, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34462, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34645, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (132009) 16777216, #[(⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06835, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v16644, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove136), (EN.Certificate.SharedKeys.v17421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v18796, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v18796, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23122, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23451, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v22447, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24433, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25271, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25531, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29573, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29573, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31993, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32479, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v33030, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34646, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-30713) 8388608, #[(⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06834, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v17257, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove168), (EN.Certificate.SharedKeys.v17421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v19664, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v19664, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23373, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23451, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v24367, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24433, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25453, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25531, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v29416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29573, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v29416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29573, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31931, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31993, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32961, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33030, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v34199, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34199, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34596, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34646, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-306147) 67108864, #[(⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06833, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove184), (EN.Certificate.SharedKeys.v18570, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove185), (EN.Certificate.SharedKeys.v18796, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19664, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v22846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23122, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23373, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23451, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29573, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v31543, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31931, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31993, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33666, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34199, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34463, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34596, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34646, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-306147) 67108864, #[(⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (7967) 67108864, #[(⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06832, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v21999, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove193), (EN.Certificate.SharedKeys.v22447, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24367, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24433, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v26230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26387, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27122, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27242, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30662, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31188, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31250, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v32421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32479, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32961, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33030, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33666, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34199, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33666, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34199, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34463, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34596, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34646, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06830 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-474009) 67108864, #[(⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06831, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v25087, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove197), (EN.Certificate.SharedKeys.v25271, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25453, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25531, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29573, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28712, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29416, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29573, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31543, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31931, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31993, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32479, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32961, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33030, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33666, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34199, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33666, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34199, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34304, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34463, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34596, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34646, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-35645) 4194304, #[(⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03300, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06842, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove105), (EN.Certificate.SharedKeys.v08145, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10765, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11615, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10772, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11622, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14082, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14407, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13226, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14546, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v14919, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14933, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-21331) 67108864, #[(⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03305, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06822, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v08145, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10736, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove205), (EN.Certificate.SharedKeys.v11615, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10743, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v11622, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14062, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14407, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13199, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v14546, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v14890, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove206), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14911, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-27115) 67108864, #[(⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03299, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v08939, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove130), (EN.Certificate.SharedKeys.v10736, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove205), (EN.Certificate.SharedKeys.v10765, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11615, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v13399, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove131), (EN.Certificate.SharedKeys.v14062, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14082, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14407, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13877, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14890, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove206), (EN.Certificate.SharedKeys.v14919, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-56479) 16777216, #[(⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03298, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v09038, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove201), (EN.Certificate.SharedKeys.v10743, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v10772, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11622, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v13399, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove131), (EN.Certificate.SharedKeys.v14062, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14082, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14407, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v14034, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v14911, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v14933, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03296 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-28289) 67108864, #[(⟨5, 255, 0, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03297, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v12093, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove134), (EN.Certificate.SharedKeys.v13199, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v13226, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14546, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v13877, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14890, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove206), (EN.Certificate.SharedKeys.v14919, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15269, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14034, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v14911, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v14933, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15432, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15525, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-70887) 33554432, #[(⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06842, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v16645, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove136), (EN.Certificate.SharedKeys.v17422, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v18797, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v18798, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19850, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23123, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v22450, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24434, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v26388, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26390, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25274, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29576, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29577, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31597, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31996, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32482, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v33034, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33761, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34309, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33762, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34310, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34651, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-219469) 67108864, #[(⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06841, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v17255, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove207), (EN.Certificate.SharedKeys.v17422, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v19665, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v19666, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19850, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23374, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v24369, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24434, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v27123, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v27126, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove208), (EN.Certificate.SharedKeys.v25534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v29419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29576, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v29420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29577, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31934, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31996, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32965, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33034, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v34204, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34309, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34205, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34310, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34601, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34651, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (266661) 67108864, #[(⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06840, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v18571, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove185), (EN.Certificate.SharedKeys.v18797, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19665, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v22847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23123, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23374, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26231, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26388, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27123, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29576, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v31545, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31597, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31934, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31996, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33670, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33761, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34204, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34309, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34467, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34601, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34651, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-200911) 16777216, #[(⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06839, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v18574, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove204), (EN.Certificate.SharedKeys.v18798, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19666, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19850, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v22847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23123, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23374, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26235, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26390, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27126, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29577, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31545, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31597, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31934, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31996, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33671, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33762, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34205, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34310, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34467, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34601, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34651, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-558901) 33554432, #[(⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06838, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v22002, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove193), (EN.Certificate.SharedKeys.v22450, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24369, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24434, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v26231, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26388, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27123, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27243, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26235, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26390, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27126, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v30663, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31190, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31252, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v32424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32482, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32965, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33034, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33670, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33761, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34204, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34309, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33671, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33762, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34205, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34310, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34467, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34601, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34651, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06836 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-313737) 33554432, #[(⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06837, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v25090, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove197), (EN.Certificate.SharedKeys.v25274, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove208), (EN.Certificate.SharedKeys.v25534, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28714, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29576, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28715, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29420, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29577, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31545, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31597, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31934, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31996, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32482, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32965, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33034, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33670, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33761, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34204, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34309, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33671, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33762, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34205, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34310, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34467, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34539, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34601, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34651, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-310767) 33554432, #[(⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03317, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove105), (EN.Certificate.SharedKeys.v08151, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10779, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11628, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10779, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11628, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14088, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14412, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13213, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14546, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove114), (EN.Certificate.SharedKeys.v14926, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14926, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15545, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-409479) 67108864, #[(⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03321, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06828, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v08151, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v11628, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v11628, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14074, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14412, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13148, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v14546, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove114), (EN.Certificate.SharedKeys.v14904, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14904, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15531, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-557327) 67108864, #[(⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03316, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove129), (EN.Certificate.SharedKeys.v09045, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove130), (EN.Certificate.SharedKeys.v10757, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v10779, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11628, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v13405, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove131), (EN.Certificate.SharedKeys.v14074, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14088, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14412, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13988, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14904, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14926, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15438, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15531, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15545, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-557327) 67108864, #[(⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03314 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1096223) 67108864, #[(⟨5, 255, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03315, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v12039, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove134), (EN.Certificate.SharedKeys.v13148, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v13213, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14546, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove114), (EN.Certificate.SharedKeys.v13988, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14904, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14926, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v13988, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v14904, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v14926, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15276, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15438, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15531, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15545, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-823375) 67108864, #[(⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v16646, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove136), (EN.Certificate.SharedKeys.v17423, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v18799, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19851, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v18799, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19851, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23124, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23453, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v22448, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24434, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v26389, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26389, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30716, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31253, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25275, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29578, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29578, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31598, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31997, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32483, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v33035, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33763, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33763, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34540, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34652, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (143341) 67108864, #[(⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06847, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v17256, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove207), (EN.Certificate.SharedKeys.v17423, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v19668, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19851, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v19668, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19851, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23376, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23453, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v24368, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24434, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v27125, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v27125, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v31191, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31253, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25454, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove208), (EN.Certificate.SharedKeys.v25535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v29421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29578, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v29421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29578, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31935, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31997, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32966, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33035, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v34206, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34206, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34602, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34652, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (120471) 67108864, #[(⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove184), (EN.Certificate.SharedKeys.v18575, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove185), (EN.Certificate.SharedKeys.v18799, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19668, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19851, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v22848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23124, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23376, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23453, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26234, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26389, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27125, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v30664, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30716, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31191, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31253, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28716, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29578, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v31546, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31598, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31935, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31997, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33672, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33763, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34206, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34468, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34540, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34602, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34652, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (120471) 67108864, #[(⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06846, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove184), (EN.Certificate.SharedKeys.v18575, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove185), (EN.Certificate.SharedKeys.v18799, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19668, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19851, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v22848, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23124, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23376, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23453, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26234, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26389, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27125, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v30664, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30716, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31191, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31253, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28716, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29578, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v31546, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31598, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31935, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31997, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33672, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33763, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34206, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34468, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34540, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34602, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34652, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (445987) 67108864, #[(⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06845, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v22000, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove193), (EN.Certificate.SharedKeys.v22448, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24368, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24434, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove145), (EN.Certificate.SharedKeys.v26234, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26389, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27125, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26234, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26389, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27125, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27244, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30664, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30716, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31191, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31253, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v32425, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32483, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32966, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33035, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33672, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33763, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34206, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33672, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33763, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34206, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34468, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34540, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34602, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34652, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06843 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1068057) 67108864, #[(⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06844, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v25091, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove197), (EN.Certificate.SharedKeys.v25275, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25454, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove208), (EN.Certificate.SharedKeys.v25535, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28716, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29578, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28716, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29421, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29578, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31546, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31598, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31935, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v31997, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32425, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32483, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32966, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33035, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33672, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33763, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34206, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33672, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33763, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34206, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34311, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34468, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34540, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34602, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34652, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-29641) 2097152, #[(⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03333, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06854, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove105), (EN.Certificate.SharedKeys.v08156, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10786, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11635, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10786, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11635, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14094, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13232, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14551, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v14947, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14947, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15564, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15737, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-971207) 67108864, #[(⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03334, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06853, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v08156, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10785, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v11635, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10785, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v11635, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14093, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v14551, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v14946, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14946, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15563, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15737, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-561435) 67108864, #[(⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03332, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove129), (EN.Certificate.SharedKeys.v08986, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove130), (EN.Certificate.SharedKeys.v10785, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove122), (EN.Certificate.SharedKeys.v10786, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11635, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v13409, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove209), (EN.Certificate.SharedKeys.v14093, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14094, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14418, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13923, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14946, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14947, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15453, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove210), (EN.Certificate.SharedKeys.v15563, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15564, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15737, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-561435) 67108864, #[(⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03330 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-58601) 16777216, #[(⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03331, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v12099, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove134), (EN.Certificate.SharedKeys.v13230, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v13232, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14551, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v13923, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14946, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove126), (EN.Certificate.SharedKeys.v14947, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v13923, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v14946, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v14947, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15287, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15453, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove210), (EN.Certificate.SharedKeys.v15563, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15564, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15737, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (253323) 67108864, #[(⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06854, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v16647, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove136), (EN.Certificate.SharedKeys.v17424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v18800, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v18800, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23125, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23454, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v22451, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24435, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v26392, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26392, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30719, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31256, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25537, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31601, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v32000, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32484, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v33036, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33764, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34312, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33764, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34312, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34541, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34653, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-359003) 67108864, #[(⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06853, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v17258, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove168), (EN.Certificate.SharedKeys.v17424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v19669, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v19669, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23377, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23454, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v24372, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24435, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v27128, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v27128, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v31194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31256, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25456, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25537, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v29424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v29424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31938, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v32000, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32967, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33036, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v34207, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34312, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34207, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34312, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34603, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34653, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (72667) 16777216, #[(⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove184), (EN.Certificate.SharedKeys.v18572, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove185), (EN.Certificate.SharedKeys.v18800, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove138), (EN.Certificate.SharedKeys.v19669, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v22849, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23125, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23377, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23454, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26392, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27128, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v30667, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30719, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31256, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28719, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v31549, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31601, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31938, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v32000, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33673, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33764, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34207, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34312, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34469, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34541, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34603, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34653, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (72667) 16777216, #[(⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (22413) 67108864, #[(⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06851, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v22003, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove193), (EN.Certificate.SharedKeys.v22451, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24372, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24435, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v26233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26392, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove146), (EN.Certificate.SharedKeys.v27128, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26233, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26392, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27128, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30667, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30719, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31194, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31256, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v32426, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32484, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32967, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33036, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33673, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33764, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34207, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34312, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33673, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33764, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34207, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34312, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34469, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34541, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34603, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34653, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06849 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1665455) 67108864, #[(⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06850, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v25093, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove197), (EN.Certificate.SharedKeys.v25277, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25456, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25537, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28719, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28719, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28852, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29581, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31549, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31601, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31938, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v32000, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32426, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32484, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32967, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33036, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33673, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33764, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34207, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34312, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33673, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33764, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34207, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34312, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34469, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34541, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34603, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34653, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-361817) 33554432, #[(⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03355, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v08162, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10732, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove205), (EN.Certificate.SharedKeys.v11641, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10798, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v11686, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14108, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13239, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v14557, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove206), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15020, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v15365, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15570, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-191) 16384, #[(⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03354, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06971, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove105), (EN.Certificate.SharedKeys.v08162, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10875, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove211), (EN.Certificate.SharedKeys.v11641, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10896, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11686, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13367, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14557, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v15048, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove212), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15107, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15365, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-45743) 4194304, #[(⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03353, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v08913, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove130), (EN.Certificate.SharedKeys.v10732, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove205), (EN.Certificate.SharedKeys.v10875, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove211), (EN.Certificate.SharedKeys.v11641, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v13419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove209), (EN.Certificate.SharedKeys.v14108, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13830, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove206), (EN.Certificate.SharedKeys.v15048, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove212), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove210), (EN.Certificate.SharedKeys.v15570, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-740013) 67108864, #[(⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03352, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v09053, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove201), (EN.Certificate.SharedKeys.v10798, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove123), (EN.Certificate.SharedKeys.v10896, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11686, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v13419, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove209), (EN.Certificate.SharedKeys.v14108, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14424, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v14042, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v15020, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v15107, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15365, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove210), (EN.Certificate.SharedKeys.v15570, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03350 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-83299) 8388608, #[(⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03351, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v12106, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove134), (EN.Certificate.SharedKeys.v13239, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v13367, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14557, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v13830, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14886, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove206), (EN.Certificate.SharedKeys.v15048, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove212), (EN.Certificate.SharedKeys.v15294, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14042, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v15020, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove127), (EN.Certificate.SharedKeys.v15107, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15365, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove200), (EN.Certificate.SharedKeys.v15457, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove210), (EN.Certificate.SharedKeys.v15570, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15637, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15743, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1773263) 67108864, #[(⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v16648, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove136), (EN.Certificate.SharedKeys.v17425, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v18791, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove213), (EN.Certificate.SharedKeys.v19853, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v18802, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23127, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23455, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v22452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24436, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove214), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26404, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27259, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v30720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25286, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25547, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28864, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28874, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29605, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31602, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v32001, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32485, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v33037, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33765, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33776, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34325, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34542, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1730803) 67108864, #[(⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06860, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v17259, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove168), (EN.Certificate.SharedKeys.v17425, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v19671, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19853, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v19681, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23379, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23455, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v24381, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24436, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v27130, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v27151, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27259, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25457, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25547, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v29425, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v29436, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29605, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31939, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v32001, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33037, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v34208, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34220, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34325, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34604, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1570479) 67108864, #[(⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06859, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v18557, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove185), (EN.Certificate.SharedKeys.v18791, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove213), (EN.Certificate.SharedKeys.v19671, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19853, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v22851, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23127, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23379, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23455, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26216, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove214), (EN.Certificate.SharedKeys.v27130, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28864, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29425, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v31550, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31602, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31939, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v32001, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33674, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33765, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34208, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34470, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34542, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34604, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2091725) 67108864, #[(⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06858, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v18576, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove204), (EN.Certificate.SharedKeys.v18802, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove140), (EN.Certificate.SharedKeys.v19681, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19861, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v22851, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove186), (EN.Certificate.SharedKeys.v23127, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23379, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23455, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v26246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26404, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27151, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27259, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v28730, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28874, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29436, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29605, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31550, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31602, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31939, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v32001, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v33685, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33776, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34220, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34325, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34470, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34542, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34604, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2398013) 67108864, #[(⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06857, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v22004, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove193), (EN.Certificate.SharedKeys.v22452, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24381, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24436, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v26216, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove187), (EN.Certificate.SharedKeys.v26382, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove214), (EN.Certificate.SharedKeys.v27130, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27247, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26246, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove194), (EN.Certificate.SharedKeys.v26404, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove148), (EN.Certificate.SharedKeys.v27151, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27259, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove203), (EN.Certificate.SharedKeys.v30668, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove188), (EN.Certificate.SharedKeys.v30720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31195, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31257, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32485, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33037, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33674, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33765, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34208, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33685, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33776, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34220, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34325, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34470, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34542, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34604, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06855 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1366155) 67108864, #[(⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06856, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v25101, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove197), (EN.Certificate.SharedKeys.v25286, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25457, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25547, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28720, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove189), (EN.Certificate.SharedKeys.v28864, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29425, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29594, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28730, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove198), (EN.Certificate.SharedKeys.v28874, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29436, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29605, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31550, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove190), (EN.Certificate.SharedKeys.v31602, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v31939, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v32001, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove195), (EN.Certificate.SharedKeys.v32485, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33037, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33674, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove191), (EN.Certificate.SharedKeys.v33765, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34208, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33685, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove196), (EN.Certificate.SharedKeys.v33776, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34220, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34325, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34470, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove192), (EN.Certificate.SharedKeys.v34542, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34604, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34654, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-544137) 33554432, #[(⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03371, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06867, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v08167, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10744, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove205), (EN.Certificate.SharedKeys.v11648, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10744, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove215), (EN.Certificate.SharedKeys.v11648, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14114, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14430, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13245, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v14567, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v14912, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove206), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v14912, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove216), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15575, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15748, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-163337) 33554432, #[(⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03370, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v06977, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove105), (EN.Certificate.SharedKeys.v08167, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove106), (EN.Certificate.SharedKeys.v10882, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11648, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v10882, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove109), (EN.Certificate.SharedKeys.v11648, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove110), (EN.Certificate.SharedKeys.v14252, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14430, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13373, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14567, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v15062, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15062, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15748, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-495087) 67108864, #[(⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03369, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove129), (EN.Certificate.SharedKeys.v08947, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove130), (EN.Certificate.SharedKeys.v10744, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove205), (EN.Certificate.SharedKeys.v10882, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove107), (EN.Certificate.SharedKeys.v11648, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove108), (EN.Certificate.SharedKeys.v13425, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove131), (EN.Certificate.SharedKeys.v14114, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove124), (EN.Certificate.SharedKeys.v14252, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove111), (EN.Certificate.SharedKeys.v14430, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove112), (EN.Certificate.SharedKeys.v13885, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14912, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove206), (EN.Certificate.SharedKeys.v15062, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v15463, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15575, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15748, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-495087) 67108864, #[(⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03367 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-7049) 1048576, #[(⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03368, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove104), (EN.Certificate.SharedKeys.v12112, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove134), (EN.Certificate.SharedKeys.v13245, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove125), (EN.Certificate.SharedKeys.v13373, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove113), (EN.Certificate.SharedKeys.v14567, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove199), (EN.Certificate.SharedKeys.v13885, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove132), (EN.Certificate.SharedKeys.v14912, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove206), (EN.Certificate.SharedKeys.v15062, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove115), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove116), (EN.Certificate.SharedKeys.v13885, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove135), (EN.Certificate.SharedKeys.v14912, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove216), (EN.Certificate.SharedKeys.v15062, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove117), (EN.Certificate.SharedKeys.v15313, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove118), (EN.Certificate.SharedKeys.v15463, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove133), (EN.Certificate.SharedKeys.v15575, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove128), (EN.Certificate.SharedKeys.v15643, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove119), (EN.Certificate.SharedKeys.v15748, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove120)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1298799) 67108864, #[(⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06867, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v16649, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove136), (EN.Certificate.SharedKeys.v17426, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v18793, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove213), (EN.Certificate.SharedKeys.v19854, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v18793, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove217), (EN.Certificate.SharedKeys.v19854, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23128, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove142), (EN.Certificate.SharedKeys.v23456, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v22453, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove144), (EN.Certificate.SharedKeys.v24438, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v26386, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove214), (EN.Certificate.SharedKeys.v27250, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v26386, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove218), (EN.Certificate.SharedKeys.v27250, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v30721, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove150), (EN.Certificate.SharedKeys.v31258, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25287, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove152), (EN.Certificate.SharedKeys.v25548, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v28865, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove154), (EN.Certificate.SharedKeys.v29595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v28865, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove156), (EN.Certificate.SharedKeys.v29595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31603, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove158), (EN.Certificate.SharedKeys.v32002, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32486, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove160), (EN.Certificate.SharedKeys.v33038, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v33766, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove162), (EN.Certificate.SharedKeys.v34314, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v33766, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove164), (EN.Certificate.SharedKeys.v34314, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34543, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove166), (EN.Certificate.SharedKeys.v34655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06862 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-298389) 33554432, #[(⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06866, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove121), (EN.Certificate.SharedKeys.v17260, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove168), (EN.Certificate.SharedKeys.v17426, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove137), (EN.Certificate.SharedKeys.v19672, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove169), (EN.Certificate.SharedKeys.v19854, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove139), (EN.Certificate.SharedKeys.v19672, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove170), (EN.Certificate.SharedKeys.v19854, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove141), (EN.Certificate.SharedKeys.v23380, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove171), (EN.Certificate.SharedKeys.v23456, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove143), (EN.Certificate.SharedKeys.v24382, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove172), (EN.Certificate.SharedKeys.v24438, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove202), (EN.Certificate.SharedKeys.v27132, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove173), (EN.Certificate.SharedKeys.v27250, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove147), (EN.Certificate.SharedKeys.v27132, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove174), (EN.Certificate.SharedKeys.v27250, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove149), (EN.Certificate.SharedKeys.v31196, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove175), (EN.Certificate.SharedKeys.v31258, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove151), (EN.Certificate.SharedKeys.v25458, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove176), (EN.Certificate.SharedKeys.v25548, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove153), (EN.Certificate.SharedKeys.v29426, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove177), (EN.Certificate.SharedKeys.v29595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove155), (EN.Certificate.SharedKeys.v29426, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove178), (EN.Certificate.SharedKeys.v29595, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove157), (EN.Certificate.SharedKeys.v31940, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove179), (EN.Certificate.SharedKeys.v32002, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove159), (EN.Certificate.SharedKeys.v32969, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove180), (EN.Certificate.SharedKeys.v33038, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove161), (EN.Certificate.SharedKeys.v34209, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove181), (EN.Certificate.SharedKeys.v34314, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove163), (EN.Certificate.SharedKeys.v34209, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove182), (EN.Certificate.SharedKeys.v34314, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove165), (EN.Certificate.SharedKeys.v34605, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove183), (EN.Certificate.SharedKeys.v34655, EN.Certificate.ReplayDegreeMaskMoves.Rows07872.maskMove167)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07984
end
