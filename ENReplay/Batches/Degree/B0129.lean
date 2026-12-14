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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08256
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1688985) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01419, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove1), (EN.Certificate.SharedKeys.v02623, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v02775, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove3), (EN.Certificate.SharedKeys.v03219, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v01705, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove5), (EN.Certificate.SharedKeys.v03104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1049661) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00486, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01278, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v01698, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02559, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v03095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02623, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v03219, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v03104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-10588305) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01415, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove13), (EN.Certificate.SharedKeys.v01698, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02635, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove14), (EN.Certificate.SharedKeys.v03095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02775, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove3), (EN.Certificate.SharedKeys.v03219, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v03229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-364139) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01288, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04069, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove15), (EN.Certificate.SharedKeys.v04319, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v05491, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06656, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v05540, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v08338, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07249, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07784, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09856, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09905, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10531, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11422, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-59021) 4194304, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01283, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04210, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove31), (EN.Certificate.SharedKeys.v04319, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v06208, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06656, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v06257, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v09089, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (EN.Certificate.SharedKeys.v07784, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v10277, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove36), (EN.Certificate.SharedKeys.v10475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10308, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10531, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11197, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11422, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2147709) 67108864, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01274, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v07041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove39), (EN.Certificate.SharedKeys.v07249, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (EN.Certificate.SharedKeys.v07784, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove40), (EN.Certificate.SharedKeys.v09856, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10277, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove36), (EN.Certificate.SharedKeys.v10475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove41), (EN.Certificate.SharedKeys.v09905, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10308, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10531, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10930, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove42), (EN.Certificate.SharedKeys.v10996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11197, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11422, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (909739) 33554432, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01279, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04991, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove43), (EN.Certificate.SharedKeys.v05491, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06208, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06656, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v07409, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08338, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09089, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove40), (EN.Certificate.SharedKeys.v09856, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10277, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove36), (EN.Certificate.SharedKeys.v10475, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10930, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove42), (EN.Certificate.SharedKeys.v10996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11197, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11422, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (863153) 16777216, #[(⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01276, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v05013, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove45), (EN.Certificate.SharedKeys.v05540, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06257, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v07409, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08338, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09089, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09759, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove41), (EN.Certificate.SharedKeys.v09905, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10308, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10531, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10930, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove42), (EN.Certificate.SharedKeys.v10996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11197, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11422, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (399897) 8388608, #[(⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07043, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v16778, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (EN.Certificate.SharedKeys.v17456, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18953, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v20046, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v19895, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20218, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23533, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23704, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24480, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v25062, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26006, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v28154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27610, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28664, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32729, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v25070, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26012, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v28162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28681, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32237, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32738, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v28074, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30313, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v34896, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34916, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35036, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6213573) 67108864, #[(⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07042, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17028, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove79), (EN.Certificate.SharedKeys.v17456, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18984, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20046, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v20109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20218, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23704, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24701, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25062, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v28433, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28664, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32729, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24705, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25070, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26105, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v28450, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28681, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32738, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v30413, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34896, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34952, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1485) 131072, #[(⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17661, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (EN.Certificate.SharedKeys.v18953, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v18984, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20046, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v23487, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23533, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23704, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v19038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26006, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v32137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (EN.Certificate.SharedKeys.v32229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32729, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19050, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26012, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26105, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v32142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32237, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32738, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20815, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30313, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34896, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v33095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35036, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2335151) 67108864, #[(⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07040, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18929, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (EN.Certificate.SharedKeys.v19895, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20218, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23487, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23533, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23655, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23704, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v27444, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove104), (EN.Certificate.SharedKeys.v27610, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28433, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28664, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (EN.Certificate.SharedKeys.v32229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32729, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v27449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28450, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28681, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32237, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32738, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v29660, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34916, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34952, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35036, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2516887) 33554432, #[(⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07039, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18055, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (EN.Certificate.SharedKeys.v24480, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v24701, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25062, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v19038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26006, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27444, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove104), (EN.Certificate.SharedKeys.v27610, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28433, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28664, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (EN.Certificate.SharedKeys.v32229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32597, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32729, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19998, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28074, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30413, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20815, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30313, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34896, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29660, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34916, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34952, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35036, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (151951) 16777216, #[(⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove109), (EN.Certificate.SharedKeys.v24495, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v24705, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25070, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v19050, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26012, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26105, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27619, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28450, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28681, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32237, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32606, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32738, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v19998, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28074, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30413, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20815, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30313, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34896, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29660, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34916, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34952, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34994, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35036, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35078, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6449983) 67108864, #[(⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00509, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01304, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v01721, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02580, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v03141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02580, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v03141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v03153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03623, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4908375) 67108864, #[(⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00506, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01437, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove13), (EN.Certificate.SharedKeys.v01721, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02699, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove14), (EN.Certificate.SharedKeys.v03141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02699, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove110), (EN.Certificate.SharedKeys.v03141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v03235, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03623, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1322873) 33554432, #[(⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00503, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove111), (EN.Certificate.SharedKeys.v01336, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove112), (EN.Certificate.SharedKeys.v02580, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v02699, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove14), (EN.Certificate.SharedKeys.v03141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v01730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove5), (EN.Certificate.SharedKeys.v03153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03235, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03623, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1322873) 33554432, #[(⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (222097) 16777216, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01305, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04075, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove15), (EN.Certificate.SharedKeys.v04325, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v05498, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v05498, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v08345, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07254, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07790, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09863, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09863, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11003, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11429, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (797477) 67108864, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01301, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04217, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove31), (EN.Certificate.SharedKeys.v04325, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v06215, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v06215, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v09095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07603, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (EN.Certificate.SharedKeys.v07790, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v10282, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove36), (EN.Certificate.SharedKeys.v10482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10282, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11429, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-926729) 33554432, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01295, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v07047, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove39), (EN.Certificate.SharedKeys.v07254, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07603, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (EN.Certificate.SharedKeys.v07790, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove40), (EN.Certificate.SharedKeys.v09863, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10282, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove36), (EN.Certificate.SharedKeys.v10482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove41), (EN.Certificate.SharedKeys.v09863, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10282, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10934, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove42), (EN.Certificate.SharedKeys.v11003, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11429, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (186617) 16777216, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01297, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove113), (EN.Certificate.SharedKeys.v04995, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove43), (EN.Certificate.SharedKeys.v05498, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06215, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v07422, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08345, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09225, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09748, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove40), (EN.Certificate.SharedKeys.v09863, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10282, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove36), (EN.Certificate.SharedKeys.v10482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10934, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove42), (EN.Certificate.SharedKeys.v11003, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11204, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11429, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (186617) 16777216, #[(⟨5, 62, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-27579) 16777216, #[(⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44460, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07049, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v16779, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (EN.Certificate.SharedKeys.v17457, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18954, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v20047, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v19896, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20219, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23534, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23705, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v25064, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26007, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v28155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27612, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v25064, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26007, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v28155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27612, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v28077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v34730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30316, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v34897, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34917, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34995, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35037, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6618981) 33554432, #[(⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07048, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17029, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove79), (EN.Certificate.SharedKeys.v17457, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18985, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20047, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v20110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20219, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23656, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23705, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24702, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25064, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v28435, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24702, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25064, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v28435, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v30414, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34897, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34953, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34995, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1813245) 33554432, #[(⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07047, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17662, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (EN.Certificate.SharedKeys.v18954, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v18985, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20047, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v23488, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23534, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23656, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23705, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v19041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26007, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v32138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26007, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v32138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20818, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30316, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34897, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v33097, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35037, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3227239) 67108864, #[(⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07046, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18930, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (EN.Certificate.SharedKeys.v19896, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20219, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23488, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23534, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23656, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23705, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v27445, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove104), (EN.Certificate.SharedKeys.v27612, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28435, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v27445, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27612, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28435, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v29663, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34917, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34953, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34995, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33097, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35037, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (350029) 16777216, #[(⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07045, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove114), (EN.Certificate.SharedKeys.v18060, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (EN.Certificate.SharedKeys.v24482, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v24702, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25064, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v19041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26007, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27445, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove104), (EN.Certificate.SharedKeys.v27612, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28435, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (EN.Certificate.SharedKeys.v32230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32598, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v20000, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28077, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30414, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20818, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30316, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30516, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34897, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29663, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34917, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34953, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34995, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33097, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35037, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (350029) 16777216, #[(⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-7896423) 67108864, #[(⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00491, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01345, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove1), (EN.Certificate.SharedKeys.v02575, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v02711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove110), (EN.Certificate.SharedKeys.v03132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v01733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove5), (EN.Certificate.SharedKeys.v03157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03241, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-605651) 16777216, #[(⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00493, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01340, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove112), (EN.Certificate.SharedKeys.v02568, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v02702, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove14), (EN.Certificate.SharedKeys.v03127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v01733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove5), (EN.Certificate.SharedKeys.v03157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03241, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-815347) 16777216, #[(⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00503, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01296, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v01713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02568, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v03127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02575, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v03132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v03157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4042115) 33554432, #[(⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00496, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01433, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove13), (EN.Certificate.SharedKeys.v01713, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02702, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove14), (EN.Certificate.SharedKeys.v03127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove110), (EN.Certificate.SharedKeys.v03132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove4), (EN.Certificate.SharedKeys.v03241, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove7), (EN.Certificate.SharedKeys.v03617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2736205) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01346, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04087, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove15), (EN.Certificate.SharedKeys.v04337, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v05519, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06683, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v05575, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v08372, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09259, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07260, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07804, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09891, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10517, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09940, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10573, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11034, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1507081) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01341, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04230, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove31), (EN.Certificate.SharedKeys.v04337, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v06229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06683, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v06285, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v09112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09259, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07610, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (EN.Certificate.SharedKeys.v07804, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v10295, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10517, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10348, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10573, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11217, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (519095) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01332, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v07054, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove39), (EN.Certificate.SharedKeys.v07260, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07610, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (EN.Certificate.SharedKeys.v07804, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09752, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove116), (EN.Certificate.SharedKeys.v09891, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10295, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10517, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09786, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove41), (EN.Certificate.SharedKeys.v09940, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10348, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10573, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10943, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11034, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11217, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-531391) 33554432, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01337, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove118), (EN.Certificate.SharedKeys.v05519, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06229, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06683, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v07416, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08372, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09259, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09752, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove116), (EN.Certificate.SharedKeys.v09891, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10295, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10517, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10943, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11034, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11217, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (7803977) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01334, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v05038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove45), (EN.Certificate.SharedKeys.v05575, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06285, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06730, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v07416, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08372, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09259, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09786, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove41), (EN.Certificate.SharedKeys.v09940, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10348, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10573, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10943, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11034, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11217, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11442, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (416093) 33554432, #[(⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07056, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v16781, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (EN.Certificate.SharedKeys.v17458, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18956, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v20049, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v19899, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20221, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23535, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24484, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v25065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26009, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v28157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27616, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32732, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24499, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v25072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26016, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v28165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32239, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v28076, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v34734, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30315, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v34898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34920, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-8338239) 33554432, #[(⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07055, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17018, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove79), (EN.Certificate.SharedKeys.v17458, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18980, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20049, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v20111, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20221, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23657, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24679, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26088, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v28437, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32600, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32732, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24693, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v28453, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32609, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v30408, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34734, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30511, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34954, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1098713) 33554432, #[(⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07054, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17663, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (EN.Certificate.SharedKeys.v18956, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v18980, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20049, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v23489, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23535, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23657, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v19039, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26009, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26088, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v32138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32600, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32732, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19051, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26016, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v32144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32239, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32609, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20817, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30315, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30511, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v33096, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2148831) 67108864, #[(⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07053, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18932, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (EN.Certificate.SharedKeys.v19899, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20111, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20221, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23489, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23535, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23657, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23707, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v27445, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27616, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28437, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32600, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32732, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v27454, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28453, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32239, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32609, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v29662, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34920, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34954, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33096, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1621351) 67108864, #[(⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07052, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18056, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (EN.Certificate.SharedKeys.v24484, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v24679, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25065, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v19039, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26009, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26088, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27445, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27616, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28437, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28668, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32231, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32600, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32732, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28076, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30408, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34734, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20817, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30315, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30511, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29662, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34920, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34954, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33096, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (3475219) 67108864, #[(⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07051, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove109), (EN.Certificate.SharedKeys.v24499, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v24693, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25072, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v19051, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26016, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26095, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27454, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27624, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28453, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28684, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32239, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32609, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v19999, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28076, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30408, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34734, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20817, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30315, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30511, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29662, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34920, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34954, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34996, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33096, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35038, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35080, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-27478303) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00515, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01366, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove121), (EN.Certificate.SharedKeys.v02669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v02614, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove3), (EN.Certificate.SharedKeys.v03182, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove122), (EN.Certificate.SharedKeys.v01745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove5), (EN.Certificate.SharedKeys.v03186, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove123), (EN.Certificate.SharedKeys.v03633, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2279469) 33554432, #[(⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00517, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01361, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove112), (EN.Certificate.SharedKeys.v02610, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v02665, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove124), (EN.Certificate.SharedKeys.v03177, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v01745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove5), (EN.Certificate.SharedKeys.v03186, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove123), (EN.Certificate.SharedKeys.v03633, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-19209719) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00519, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove0), (EN.Certificate.SharedKeys.v01357, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove125), (EN.Certificate.SharedKeys.v01741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02665, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove124), (EN.Certificate.SharedKeys.v03177, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02614, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove3), (EN.Certificate.SharedKeys.v03182, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove122), (EN.Certificate.SharedKeys.v03191, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove123), (EN.Certificate.SharedKeys.v03633, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5934067) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00521, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove126), (EN.Certificate.SharedKeys.v01354, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v01741, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove10), (EN.Certificate.SharedKeys.v02610, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove11), (EN.Certificate.SharedKeys.v03177, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove12), (EN.Certificate.SharedKeys.v02669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove2), (EN.Certificate.SharedKeys.v03182, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove122), (EN.Certificate.SharedKeys.v03186, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove6), (EN.Certificate.SharedKeys.v03633, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove8)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-764087) 16777216, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01367, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove15), (EN.Certificate.SharedKeys.v04343, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v05533, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06697, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v05561, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06723, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v08386, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09266, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07266, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07811, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10524, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09933, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10566, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7641833) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01362, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v04235, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove31), (EN.Certificate.SharedKeys.v04343, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (EN.Certificate.SharedKeys.v06243, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06697, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v06271, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06723, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v09119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09266, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v07614, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (EN.Certificate.SharedKeys.v07811, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v10302, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10524, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10341, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10566, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v11224, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1285213) 16777216, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01353, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v07061, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove39), (EN.Certificate.SharedKeys.v07266, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (EN.Certificate.SharedKeys.v07614, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (EN.Certificate.SharedKeys.v07811, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (EN.Certificate.SharedKeys.v09756, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove127), (EN.Certificate.SharedKeys.v09898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10302, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10524, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v09782, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove41), (EN.Certificate.SharedKeys.v09933, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10341, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10566, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10953, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11224, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (6932947) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01358, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v05009, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove43), (EN.Certificate.SharedKeys.v05533, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (EN.Certificate.SharedKeys.v06243, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (EN.Certificate.SharedKeys.v06697, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (EN.Certificate.SharedKeys.v07428, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08386, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09266, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09756, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove127), (EN.Certificate.SharedKeys.v09898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (EN.Certificate.SharedKeys.v10302, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (EN.Certificate.SharedKeys.v10524, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (EN.Certificate.SharedKeys.v10953, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11224, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1928251) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01355, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (EN.Certificate.SharedKeys.v05027, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove45), (EN.Certificate.SharedKeys.v05561, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (EN.Certificate.SharedKeys.v06271, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (EN.Certificate.SharedKeys.v06723, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (EN.Certificate.SharedKeys.v07428, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (EN.Certificate.SharedKeys.v08386, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (EN.Certificate.SharedKeys.v09119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (EN.Certificate.SharedKeys.v09266, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (EN.Certificate.SharedKeys.v09782, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove41), (EN.Certificate.SharedKeys.v09933, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (EN.Certificate.SharedKeys.v10341, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (EN.Certificate.SharedKeys.v10566, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (EN.Certificate.SharedKeys.v10953, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (EN.Certificate.SharedKeys.v11041, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (EN.Certificate.SharedKeys.v11224, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (EN.Certificate.SharedKeys.v11449, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (23203) 33554432, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07063, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v16782, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (EN.Certificate.SharedKeys.v17459, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18957, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v20050, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v19900, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20222, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23536, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24486, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v25067, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26011, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v28158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24497, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v25071, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26014, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v28164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27623, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28683, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v28079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v34735, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30318, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v34899, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34921, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35039, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-341665) 1048576, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07062, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17019, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove128), (EN.Certificate.SharedKeys.v17459, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18981, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove129), (EN.Certificate.SharedKeys.v20050, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v20112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20222, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23658, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24692, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25067, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v28438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24680, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25071, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v28452, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28683, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v30411, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove130), (EN.Certificate.SharedKeys.v34735, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30513, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove131), (EN.Certificate.SharedKeys.v34899, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34955, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (584971) 16777216, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07061, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17664, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (EN.Certificate.SharedKeys.v18957, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v18981, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove129), (EN.Certificate.SharedKeys.v20050, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v23490, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23536, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23658, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v19042, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26011, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v32139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19045, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26014, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v32143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20820, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30318, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30513, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove131), (EN.Certificate.SharedKeys.v34899, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35039, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4643205) 67108864, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07060, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18933, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (EN.Certificate.SharedKeys.v19900, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20222, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23490, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23536, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23658, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23708, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v27448, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove104), (EN.Certificate.SharedKeys.v27617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v27453, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27623, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28452, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28683, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v29665, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34921, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34955, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35039, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (9125747) 67108864, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07059, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18061, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (EN.Certificate.SharedKeys.v24486, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v24692, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25067, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v19042, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26011, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26093, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27448, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove104), (EN.Certificate.SharedKeys.v27617, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28438, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28669, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (EN.Certificate.SharedKeys.v32232, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32601, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32733, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v20001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30411, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove130), (EN.Certificate.SharedKeys.v34735, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20820, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30318, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30513, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove131), (EN.Certificate.SharedKeys.v34899, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29665, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34921, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34955, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35039, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-42275) 4194304, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07058, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18066, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove109), (EN.Certificate.SharedKeys.v24497, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v24680, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25071, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v19045, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26014, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26090, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27453, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27623, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28452, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28683, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32238, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32608, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32740, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28079, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30411, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove130), (EN.Certificate.SharedKeys.v34735, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20820, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30318, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30513, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove131), (EN.Certificate.SharedKeys.v34899, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29665, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34921, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34955, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34997, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33098, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35039, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2621249) 67108864, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07070, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v16783, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (EN.Certificate.SharedKeys.v17460, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18950, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v20052, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v19898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20224, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23538, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24487, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v25068, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26000, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v28160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27615, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32236, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32737, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24500, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (EN.Certificate.SharedKeys.v25073, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v28167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v27622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28686, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32243, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v28081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v34736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30310, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v34900, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34922, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34998, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35040, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1643307) 8388608, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07069, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17030, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove79), (EN.Certificate.SharedKeys.v17460, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (EN.Certificate.SharedKeys.v18976, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20052, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v20114, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20224, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23661, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v24703, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25068, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v26082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v28440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32605, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32737, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v24706, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (EN.Certificate.SharedKeys.v25073, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (EN.Certificate.SharedKeys.v26084, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v28455, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28686, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32613, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v30404, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v30501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34900, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v34956, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34998, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v35082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1588199) 67108864, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07068, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v17659, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (EN.Certificate.SharedKeys.v18950, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (EN.Certificate.SharedKeys.v18976, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (EN.Certificate.SharedKeys.v20052, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (EN.Certificate.SharedKeys.v23491, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23538, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23661, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v19033, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26000, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v32141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32236, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32605, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32737, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v19036, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (EN.Certificate.SharedKeys.v26001, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (EN.Certificate.SharedKeys.v26084, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (EN.Certificate.SharedKeys.v28167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (EN.Certificate.SharedKeys.v32147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32243, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32613, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v20813, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30310, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34900, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v33100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35040, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (6418607) 67108864, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07067, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18922, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (EN.Certificate.SharedKeys.v19898, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (EN.Certificate.SharedKeys.v20114, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (EN.Certificate.SharedKeys.v20224, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (EN.Certificate.SharedKeys.v23491, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (EN.Certificate.SharedKeys.v23538, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (EN.Certificate.SharedKeys.v23661, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (EN.Certificate.SharedKeys.v23711, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (EN.Certificate.SharedKeys.v27447, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27615, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32236, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32605, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32737, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v27452, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (EN.Certificate.SharedKeys.v27622, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (EN.Certificate.SharedKeys.v28455, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (EN.Certificate.SharedKeys.v28686, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (EN.Certificate.SharedKeys.v32147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (EN.Certificate.SharedKeys.v32243, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (EN.Certificate.SharedKeys.v32613, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (EN.Certificate.SharedKeys.v32745, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (EN.Certificate.SharedKeys.v29666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34922, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34956, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34998, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35040, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (715755) 67108864, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07066, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (EN.Certificate.SharedKeys.v18059, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (EN.Certificate.SharedKeys.v24487, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (EN.Certificate.SharedKeys.v24703, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (EN.Certificate.SharedKeys.v25068, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (EN.Certificate.SharedKeys.v19033, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (EN.Certificate.SharedKeys.v26000, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (EN.Certificate.SharedKeys.v26082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (EN.Certificate.SharedKeys.v28160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (EN.Certificate.SharedKeys.v27447, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (EN.Certificate.SharedKeys.v27615, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (EN.Certificate.SharedKeys.v28440, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (EN.Certificate.SharedKeys.v28671, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (EN.Certificate.SharedKeys.v32141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (EN.Certificate.SharedKeys.v32236, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (EN.Certificate.SharedKeys.v32605, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (EN.Certificate.SharedKeys.v32737, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (EN.Certificate.SharedKeys.v20003, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (EN.Certificate.SharedKeys.v28081, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (EN.Certificate.SharedKeys.v30404, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (EN.Certificate.SharedKeys.v34736, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (EN.Certificate.SharedKeys.v20813, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (EN.Certificate.SharedKeys.v30310, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (EN.Certificate.SharedKeys.v30501, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (EN.Certificate.SharedKeys.v34900, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (EN.Certificate.SharedKeys.v29666, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (EN.Certificate.SharedKeys.v34922, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (EN.Certificate.SharedKeys.v34956, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (EN.Certificate.SharedKeys.v34998, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (EN.Certificate.SharedKeys.v33100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (EN.Certificate.SharedKeys.v35040, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (EN.Certificate.SharedKeys.v35082, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (EN.Certificate.SharedKeys.v35133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08304
end
