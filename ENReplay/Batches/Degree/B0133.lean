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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08448
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926
public import ENReplay.Keys.P033
public import ENReplay.Keys.P043

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1514557) 33554432, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v02134, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove108), (EN.Certificate.SharedKeys.v02909, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v02973, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove105), (EN.Certificate.SharedKeys.v03432, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03166, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03585, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03597, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove129), (EN.Certificate.SharedKeys.v03753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (66037) 33554432, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01615, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove111), (EN.Certificate.SharedKeys.v04419, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v05734, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (EN.Certificate.SharedKeys.v06897, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v05760, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove113), (EN.Certificate.SharedKeys.v06923, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08508, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09433, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07376, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v08011, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10820, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10859, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11389, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-636911) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01610, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04298, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove119), (EN.Certificate.SharedKeys.v04419, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v06495, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06897, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v06523, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06923, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v09252, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09433, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07698, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v08011, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10511, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10820, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10595, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10859, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11571, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3916977) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01601, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v07179, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove17), (EN.Certificate.SharedKeys.v07376, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v07698, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v08011, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v09885, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10511, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10820, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v09955, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10595, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10859, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11389, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11571, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-218865) 33554432, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01606, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05256, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove25), (EN.Certificate.SharedKeys.v05734, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (EN.Certificate.SharedKeys.v06495, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06897, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v08379, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08508, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09252, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09433, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09885, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10511, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10820, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v11164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11389, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11571, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01600 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (38713) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01603, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05319, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove29), (EN.Certificate.SharedKeys.v05760, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove113), (EN.Certificate.SharedKeys.v06523, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06923, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08379, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08508, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09252, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09433, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09955, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10595, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10859, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11389, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11571, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-266495) 33554432, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17477, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19430, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20089, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19918, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20261, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23563, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23756, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24523, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v25106, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26580, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28224, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28735, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32298, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32811, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24532, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (EN.Certificate.SharedKeys.v25110, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26588, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28230, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27670, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28749, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32304, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32818, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34690, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34767, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34890, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34988, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35337, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35449, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-469453) 33554432, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07180, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17043, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove131), (EN.Certificate.SharedKeys.v17477, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19461, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove132), (EN.Certificate.SharedKeys.v20089, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20130, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20261, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23756, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25106, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26643, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28224, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28493, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28735, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32811, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24725, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25110, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26635, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28230, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28507, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28749, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32674, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32818, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34733, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34767, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35213, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35388, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35449, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2419021) 67108864, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07179, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17748, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19430, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19461, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove132), (EN.Certificate.SharedKeys.v20089, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23515, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23563, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23756, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22738, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26580, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26643, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28224, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32177, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32298, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32811, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22742, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26588, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26635, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28230, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32304, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32674, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32818, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30507, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34890, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35337, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35388, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35449, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5457909) 67108864, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07178, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19399, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19918, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20130, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20261, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23515, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23563, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23756, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27525, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28493, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28735, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32177, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32298, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32811, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27531, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27670, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28507, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28749, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32304, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32674, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32818, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34946, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34988, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35213, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35337, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35388, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35449, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (217795) 33554432, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07177, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21829, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24523, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v24737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25106, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22738, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26580, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26643, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28224, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27525, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28493, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28735, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32177, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32298, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32811, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28078, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34690, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34733, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34767, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30507, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34890, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34946, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34988, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35213, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35337, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35388, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35449, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07175 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1485201) 67108864, #[(⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07176, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21835, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove94), (EN.Certificate.SharedKeys.v24532, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (EN.Certificate.SharedKeys.v24725, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25110, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v22742, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26588, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26635, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28230, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27531, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27670, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28507, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28749, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32304, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32674, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32818, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v28078, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34690, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34733, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34767, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30507, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34890, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34946, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34988, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35213, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35286, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35337, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35388, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35449, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-526361) 8388608, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16807, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17478, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19419, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20091, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19919, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20263, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23565, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23759, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24524, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v25107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26563, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28226, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27660, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32302, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32815, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24535, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (EN.Certificate.SharedKeys.v25112, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26565, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28233, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27673, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32309, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32823, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34691, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34768, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34891, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34989, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35245, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35338, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1715305) 67108864, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17054, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17478, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19452, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20091, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20132, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20263, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23684, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23759, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24748, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26621, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28226, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28495, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32671, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32815, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25112, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26622, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28233, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28510, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32823, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34736, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34768, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35214, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35245, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35389, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (272769) 33554432, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07186, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17740, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19419, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19452, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20091, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23516, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23565, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23684, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23759, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22727, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26563, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26621, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28226, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32302, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32671, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32815, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22731, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26565, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26622, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28233, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32309, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32823, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30499, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34891, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35287, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35338, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35389, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3147949) 33554432, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07185, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19383, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19919, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20132, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20263, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23516, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23565, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23684, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23759, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27523, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27660, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28495, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32302, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32671, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32815, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27673, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28510, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32309, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32823, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34947, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34989, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35214, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35245, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35287, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35338, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35389, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-833917) 67108864, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21826, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24524, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v24748, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25107, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22727, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26563, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26621, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28226, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27523, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27660, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28495, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32302, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32671, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32815, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28081, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34691, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34736, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34768, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30499, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34891, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34947, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34989, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35214, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35245, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35287, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35338, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35389, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07182 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (269203) 67108864, #[(⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21850, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove94), (EN.Certificate.SharedKeys.v24535, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (EN.Certificate.SharedKeys.v24751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25112, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v22731, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26565, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26622, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28233, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27673, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28510, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32188, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32309, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32823, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v28081, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34691, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34736, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34768, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30499, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34891, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35158, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34947, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34989, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35214, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35245, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35287, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35338, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35389, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2726189) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00591, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01672, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove104), (EN.Certificate.SharedKeys.v01782, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v03030, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove122), (EN.Certificate.SharedKeys.v03345, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03070, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove106), (EN.Certificate.SharedKeys.v03471, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03612, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove107), (EN.Certificate.SharedKeys.v03708, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove133)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1297827) 33554432, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00601, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v01782, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v02791, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03345, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v02930, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v03471, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove134), (EN.Certificate.SharedKeys.v03708, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove133)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2536507) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00588, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v02034, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove108), (EN.Certificate.SharedKeys.v02791, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03030, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove122), (EN.Certificate.SharedKeys.v03345, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03092, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove134), (EN.Certificate.SharedKeys.v03612, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove107), (EN.Certificate.SharedKeys.v03708, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove133)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00585 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4802853) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00586, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v02245, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove110), (EN.Certificate.SharedKeys.v02930, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v03070, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove106), (EN.Certificate.SharedKeys.v03471, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03092, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove134), (EN.Certificate.SharedKeys.v03612, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove107), (EN.Certificate.SharedKeys.v03708, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove133)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-306317) 16777216, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01673, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04199, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove111), (EN.Certificate.SharedKeys.v04437, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v05798, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove26), (EN.Certificate.SharedKeys.v06967, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v05810, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove30), (EN.Certificate.SharedKeys.v06994, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08524, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09469, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07388, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v08044, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10180, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10893, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove22), (EN.Certificate.SharedKeys.v10919, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-371171) 33554432, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01668, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04274, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove1), (EN.Certificate.SharedKeys.v04437, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v06586, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06967, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v06635, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06994, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v09319, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09469, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07682, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove135), (EN.Certificate.SharedKeys.v08044, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10893, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10686, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10919, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11596, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (351673) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01659, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v07193, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove17), (EN.Certificate.SharedKeys.v07388, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v07682, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove135), (EN.Certificate.SharedKeys.v08044, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v09983, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10180, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10893, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10011, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove22), (EN.Certificate.SharedKeys.v10686, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10919, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11596, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-87991) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05368, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove25), (EN.Certificate.SharedKeys.v05798, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove26), (EN.Certificate.SharedKeys.v06586, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06967, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v08439, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08524, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09319, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09469, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09983, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10180, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10893, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v11244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11596, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01658 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (209053) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01661, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05403, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove29), (EN.Certificate.SharedKeys.v05810, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove30), (EN.Certificate.SharedKeys.v06635, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06994, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08439, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08524, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09319, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09469, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v10011, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove22), (EN.Certificate.SharedKeys.v10686, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10919, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11469, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11596, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-983515) 67108864, #[(⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07195, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16811, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17479, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19433, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20096, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19920, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20268, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23765, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24536, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v25114, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26591, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28241, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27675, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28760, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32310, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32831, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24539, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove48), (EN.Certificate.SharedKeys.v25119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26594, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28246, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27680, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28765, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32316, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32837, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34695, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35246, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35339, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35451, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-255209) 33554432, #[(⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07194, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17038, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17479, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19457, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20096, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20127, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove136), (EN.Certificate.SharedKeys.v20268, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23678, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23765, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24720, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25114, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26631, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28241, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28518, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28760, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32831, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24735, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26642, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28246, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28523, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28765, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32693, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32837, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34741, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35215, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35246, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35390, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35451, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (911573) 67108864, #[(⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07193, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17749, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19433, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19457, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20096, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23518, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23678, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23765, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22739, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26591, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26631, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28241, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32310, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32831, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26594, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26642, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28246, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32195, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32316, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32693, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32837, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30510, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35288, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35339, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35390, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35451, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (56559) 67108864, #[(⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07192, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19402, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19920, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20127, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove136), (EN.Certificate.SharedKeys.v20268, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23518, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23678, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23765, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27549, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27675, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28518, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28760, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32310, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32831, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27552, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27680, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28523, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28765, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32195, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32316, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32693, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32837, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34957, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35215, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35246, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35288, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35339, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35390, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35451, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-120271) 33554432, #[(⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07191, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21830, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24536, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v24720, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25114, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22739, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26591, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26631, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28241, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27549, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27675, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28518, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28760, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32189, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32310, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32831, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28083, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34695, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34741, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30510, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34957, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35215, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35246, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35288, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35339, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35390, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35451, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07189 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (45927) 16777216, #[(⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21857, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove94), (EN.Certificate.SharedKeys.v24539, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove48), (EN.Certificate.SharedKeys.v24735, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25119, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v22753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26594, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26642, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28246, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27552, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27680, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28523, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28765, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32195, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32316, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32693, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32837, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v28083, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34695, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34741, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30510, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34901, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34957, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34999, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35215, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35246, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35288, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35339, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35390, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35451, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4630793) 67108864, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00620, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01689, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove104), (EN.Certificate.SharedKeys.v01798, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v03049, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove122), (EN.Certificate.SharedKeys.v03382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03049, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove106), (EN.Certificate.SharedKeys.v03382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03627, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove123), (EN.Certificate.SharedKeys.v03722, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove133)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-851) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00627, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01548, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v01798, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v02825, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v02825, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v03382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03537, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove134), (EN.Certificate.SharedKeys.v03722, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove133)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00616 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-823735) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00617, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove124), (EN.Certificate.SharedKeys.v02113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove108), (EN.Certificate.SharedKeys.v02825, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03049, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove122), (EN.Certificate.SharedKeys.v03382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03150, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03537, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove134), (EN.Certificate.SharedKeys.v03627, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove123), (EN.Certificate.SharedKeys.v03722, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove133)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-823735) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-181765) 16777216, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01690, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04205, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove111), (EN.Certificate.SharedKeys.v04443, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v05803, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove26), (EN.Certificate.SharedKeys.v06980, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v05803, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove30), (EN.Certificate.SharedKeys.v06980, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08529, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove138), (EN.Certificate.SharedKeys.v09476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07393, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v08050, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10900, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove22), (EN.Certificate.SharedKeys.v10900, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11757, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (265755) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01686, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04281, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove1), (EN.Certificate.SharedKeys.v04443, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v06600, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06980, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v06600, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06980, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v09326, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove135), (EN.Certificate.SharedKeys.v08050, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10665, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10900, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10665, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10900, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11602, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11757, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-641427) 8388608, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01680, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v07199, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove17), (EN.Certificate.SharedKeys.v07393, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v07688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove135), (EN.Certificate.SharedKeys.v08050, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v09990, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10665, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10900, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v09990, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove22), (EN.Certificate.SharedKeys.v10665, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10900, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11251, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11602, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11757, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01679 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (627657) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01682, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove125), (EN.Certificate.SharedKeys.v05382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove25), (EN.Certificate.SharedKeys.v05803, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove26), (EN.Certificate.SharedKeys.v06600, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06980, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v08453, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08529, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove138), (EN.Certificate.SharedKeys.v09326, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09990, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10665, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10900, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v11251, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11602, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11757, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (627657) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-170067) 67108864, #[(⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07201, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16812, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17480, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19434, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20097, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19921, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20269, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23567, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23766, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24537, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v25116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26592, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28242, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27676, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24537, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove48), (EN.Certificate.SharedKeys.v25116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26592, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28242, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27676, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34696, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove139), (EN.Certificate.SharedKeys.v34773, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34902, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35191, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35247, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35340, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35452, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-119613) 67108864, #[(⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07200, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17039, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17480, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19458, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20097, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20128, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove136), (EN.Certificate.SharedKeys.v20269, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23766, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24722, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26633, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28242, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24722, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26633, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28242, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34742, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34773, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35191, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35216, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35247, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35391, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35452, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1675083) 67108864, #[(⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07199, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17750, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19434, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19458, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20097, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23567, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23766, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22743, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26592, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26633, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28242, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22743, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26592, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26633, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28242, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30512, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34902, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35191, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35289, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35340, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35391, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35452, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1559869) 67108864, #[(⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07198, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19403, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19921, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20128, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove136), (EN.Certificate.SharedKeys.v20269, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23567, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23766, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27550, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27676, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27550, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27676, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34958, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35216, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35247, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35289, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35340, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35391, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35452, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07196 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-157463) 67108864, #[(⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07197, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove95), (EN.Certificate.SharedKeys.v21836, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24537, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v24722, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22743, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26592, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26633, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28242, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27550, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27676, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32311, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28085, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34696, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove139), (EN.Certificate.SharedKeys.v34742, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34773, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30512, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34902, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35191, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34958, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v35000, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35216, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35247, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35289, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35340, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35391, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35452, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-157463) 67108864, #[(⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-6925) 2097152, #[(⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07208, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16813, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17481, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19421, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20099, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19922, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20271, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23569, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23769, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24538, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v25117, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27678, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28763, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32315, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32836, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24541, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove48), (EN.Certificate.SharedKeys.v25120, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26567, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28248, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27682, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28767, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32320, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32841, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34698, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34776, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34903, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35192, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35001, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35248, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35341, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35453, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-271069) 8388608, #[(⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07207, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17044, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17481, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20099, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20131, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove136), (EN.Certificate.SharedKeys.v20271, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23683, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23769, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25117, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26618, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28763, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32692, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32836, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24739, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25120, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26620, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28248, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28525, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28767, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32697, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32841, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34776, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35192, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35217, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35248, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35392, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35453, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (42143) 4194304, #[(⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17741, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19421, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20099, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23520, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23569, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23683, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23769, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22728, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26618, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32194, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32315, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32692, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32836, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26567, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26620, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28248, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32199, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32320, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32697, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32841, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30500, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34903, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35192, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35341, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35392, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35453, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1105627) 67108864, #[(⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07205, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19385, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19922, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20131, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove136), (EN.Certificate.SharedKeys.v20271, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23520, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23569, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23683, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23769, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27546, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27678, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28763, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32194, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32315, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32692, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32836, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27547, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27682, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28525, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28767, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32199, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32320, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32697, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32841, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34959, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v35001, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35217, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35248, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35341, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35392, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35453, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-633507) 33554432, #[(⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07204, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21833, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24538, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v24726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25117, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22728, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26618, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28244, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27546, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27678, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28763, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32194, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32315, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32692, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32836, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28088, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34698, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34776, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30500, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34903, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35192, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34959, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v35001, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35217, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35248, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35341, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35392, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35453, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07202 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-548959) 67108864, #[(⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07203, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove94), (EN.Certificate.SharedKeys.v24541, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove48), (EN.Certificate.SharedKeys.v24739, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25120, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v22732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26567, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26620, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28248, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27547, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27682, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28525, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28767, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32199, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32320, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32697, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32841, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v28088, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34698, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34776, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30500, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34903, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35192, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34959, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v35001, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35217, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35248, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35341, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35392, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35453, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2665273) 67108864, #[(⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07214, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16814, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17482, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19417, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20102, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19923, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20274, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23572, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24542, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v25122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26561, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28253, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24542, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove48), (EN.Certificate.SharedKeys.v25122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26561, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28253, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34699, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34777, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34904, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35193, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35002, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35249, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35342, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35454, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1168663) 67108864, #[(⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07213, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17055, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17482, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19448, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20102, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove136), (EN.Certificate.SharedKeys.v20274, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26616, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28253, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32707, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26616, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28253, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32707, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34749, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34777, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35162, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35193, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35218, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35249, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35393, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35454, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (366105) 33554432, #[(⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07212, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19417, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19448, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20102, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23522, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23572, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26561, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26616, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28253, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32707, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26561, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26616, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28253, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32707, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30498, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34904, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35162, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35193, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35291, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35342, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35393, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35454, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (401503) 16777216, #[(⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07211, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19380, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19923, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20133, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove136), (EN.Certificate.SharedKeys.v20274, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23522, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23572, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove137), (EN.Certificate.SharedKeys.v23775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27545, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32707, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27545, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32707, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34960, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v35002, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35218, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35249, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35291, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35342, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35393, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35454, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07209 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-599933) 67108864, #[(⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07210, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove95), (EN.Certificate.SharedKeys.v21848, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24542, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v24753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25122, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26561, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26616, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28253, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27545, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28772, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32330, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32707, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32851, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28098, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34699, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34749, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34777, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30498, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34904, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35162, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35193, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34960, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v35002, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35218, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35249, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35291, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35342, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35393, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35454, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-599933) 67108864, #[(⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3059849) 67108864, #[(⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07220, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (EN.Certificate.SharedKeys.v16815, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove141), (EN.Certificate.SharedKeys.v17483, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove142), (EN.Certificate.SharedKeys.v19904, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove143), (EN.Certificate.SharedKeys.v20275, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (EN.Certificate.SharedKeys.v19915, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove145), (EN.Certificate.SharedKeys.v20290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (EN.Certificate.SharedKeys.v23574, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove147), (EN.Certificate.SharedKeys.v23844, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (EN.Certificate.SharedKeys.v24570, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove149), (EN.Certificate.SharedKeys.v25238, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (EN.Certificate.SharedKeys.v27635, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (EN.Certificate.SharedKeys.v28775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (EN.Certificate.SharedKeys.v27669, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove153), (EN.Certificate.SharedKeys.v28805, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (EN.Certificate.SharedKeys.v24570, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove157), (EN.Certificate.SharedKeys.v25238, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove158), (EN.Certificate.SharedKeys.v27635, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove159), (EN.Certificate.SharedKeys.v28775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (EN.Certificate.SharedKeys.v27669, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove161), (EN.Certificate.SharedKeys.v28805, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (EN.Certificate.SharedKeys.v32545, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove165), (EN.Certificate.SharedKeys.v34806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (EN.Certificate.SharedKeys.v35011, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (EN.Certificate.SharedKeys.v35301, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (EN.Certificate.SharedKeys.v35018, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (EN.Certificate.SharedKeys.v35309, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (EN.Certificate.SharedKeys.v35479, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (EN.Certificate.SharedKeys.v35566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (121691) 67108864, #[(⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07219, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (EN.Certificate.SharedKeys.v17288, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove173), (EN.Certificate.SharedKeys.v17483, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove142), (EN.Certificate.SharedKeys.v20135, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove174), (EN.Certificate.SharedKeys.v20275, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (EN.Certificate.SharedKeys.v20142, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove175), (EN.Certificate.SharedKeys.v20290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (EN.Certificate.SharedKeys.v23776, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove176), (EN.Certificate.SharedKeys.v23844, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (EN.Certificate.SharedKeys.v25155, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove177), (EN.Certificate.SharedKeys.v25238, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove150), (EN.Certificate.SharedKeys.v28533, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (EN.Certificate.SharedKeys.v28775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (EN.Certificate.SharedKeys.v28552, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove179), (EN.Certificate.SharedKeys.v28805, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (EN.Certificate.SharedKeys.v32852, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (EN.Certificate.SharedKeys.v25155, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove181), (EN.Certificate.SharedKeys.v25238, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove158), (EN.Certificate.SharedKeys.v28533, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove182), (EN.Certificate.SharedKeys.v28775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (EN.Certificate.SharedKeys.v28552, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove183), (EN.Certificate.SharedKeys.v28805, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (EN.Certificate.SharedKeys.v32852, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (EN.Certificate.SharedKeys.v34778, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove185), (EN.Certificate.SharedKeys.v34806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove166), (EN.Certificate.SharedKeys.v35250, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (EN.Certificate.SharedKeys.v35301, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (EN.Certificate.SharedKeys.v35258, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (EN.Certificate.SharedKeys.v35309, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (EN.Certificate.SharedKeys.v35521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (EN.Certificate.SharedKeys.v35566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-99145) 16777216, #[(⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07218, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (EN.Certificate.SharedKeys.v18938, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove189), (EN.Certificate.SharedKeys.v19904, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove143), (EN.Certificate.SharedKeys.v20135, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove174), (EN.Certificate.SharedKeys.v20275, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove144), (EN.Certificate.SharedKeys.v23526, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove190), (EN.Certificate.SharedKeys.v23574, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove147), (EN.Certificate.SharedKeys.v23776, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove176), (EN.Certificate.SharedKeys.v23844, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (EN.Certificate.SharedKeys.v27465, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove191), (EN.Certificate.SharedKeys.v27635, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove151), (EN.Certificate.SharedKeys.v28533, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove178), (EN.Certificate.SharedKeys.v28775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove152), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove192), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (EN.Certificate.SharedKeys.v32852, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (EN.Certificate.SharedKeys.v27465, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove193), (EN.Certificate.SharedKeys.v27635, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove159), (EN.Certificate.SharedKeys.v28533, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove182), (EN.Certificate.SharedKeys.v28775, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove160), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove194), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (EN.Certificate.SharedKeys.v32852, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (EN.Certificate.SharedKeys.v33109, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove195), (EN.Certificate.SharedKeys.v35011, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove167), (EN.Certificate.SharedKeys.v35250, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove186), (EN.Certificate.SharedKeys.v35301, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove168), (EN.Certificate.SharedKeys.v35455, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove196), (EN.Certificate.SharedKeys.v35479, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (EN.Certificate.SharedKeys.v35521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (EN.Certificate.SharedKeys.v35566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-217439) 67108864, #[(⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 926, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7089, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59325, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59326, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07217, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove140), (EN.Certificate.SharedKeys.v18958, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove197), (EN.Certificate.SharedKeys.v19915, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove145), (EN.Certificate.SharedKeys.v20142, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove175), (EN.Certificate.SharedKeys.v20290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove146), (EN.Certificate.SharedKeys.v23526, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove190), (EN.Certificate.SharedKeys.v23574, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove147), (EN.Certificate.SharedKeys.v23776, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove176), (EN.Certificate.SharedKeys.v23844, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove148), (EN.Certificate.SharedKeys.v27489, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove198), (EN.Certificate.SharedKeys.v27669, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove153), (EN.Certificate.SharedKeys.v28552, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove179), (EN.Certificate.SharedKeys.v28805, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove154), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove192), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove155), (EN.Certificate.SharedKeys.v32852, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove180), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove156), (EN.Certificate.SharedKeys.v27489, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove199), (EN.Certificate.SharedKeys.v27669, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove161), (EN.Certificate.SharedKeys.v28552, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove183), (EN.Certificate.SharedKeys.v28805, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove162), (EN.Certificate.SharedKeys.v32331, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove194), (EN.Certificate.SharedKeys.v32427, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove163), (EN.Certificate.SharedKeys.v32852, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove184), (EN.Certificate.SharedKeys.v32968, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove164), (EN.Certificate.SharedKeys.v33118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove200), (EN.Certificate.SharedKeys.v35018, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove169), (EN.Certificate.SharedKeys.v35258, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove187), (EN.Certificate.SharedKeys.v35309, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove170), (EN.Certificate.SharedKeys.v35455, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove196), (EN.Certificate.SharedKeys.v35479, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove171), (EN.Certificate.SharedKeys.v35521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove188), (EN.Certificate.SharedKeys.v35566, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove172)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08560
end
