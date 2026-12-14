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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-610131) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01647, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04303, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove1), (EN.Certificate.SharedKeys.v04431, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v06558, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06948, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v06572, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06955, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v09285, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07668, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v07971, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10553, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10846, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10560, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10853, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11589, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11744, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1445061) 16777216, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01638, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v07146, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove17), (EN.Certificate.SharedKeys.v07347, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove18), (EN.Certificate.SharedKeys.v07668, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v07971, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v09920, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10553, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10846, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v09927, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove22), (EN.Certificate.SharedKeys.v10560, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10853, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11415, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11589, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11744, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (407297) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01643, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05347, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove25), (EN.Certificate.SharedKeys.v05786, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove26), (EN.Certificate.SharedKeys.v06558, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06948, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v08425, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09285, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09920, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10553, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10846, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v11190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11415, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11589, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11744, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-45735) 1048576, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01640, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05361, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove29), (EN.Certificate.SharedKeys.v05791, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove30), (EN.Certificate.SharedKeys.v06572, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06955, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08425, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09285, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09450, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09927, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove22), (EN.Certificate.SharedKeys.v10560, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10853, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove14), (EN.Certificate.SharedKeys.v11190, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11415, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11589, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11744, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3076163) 67108864, #[(⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07148, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17472, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19410, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20076, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19912, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20254, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23556, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23748, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24527, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v25097, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26549, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28742, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32289, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32801, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24528, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove48), (EN.Certificate.SharedKeys.v25098, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26550, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28207, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27665, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28743, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32802, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34693, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34882, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34980, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35237, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35332, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35444, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-841735) 67108864, #[(⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07147, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17041, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17472, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19439, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20076, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20124, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20254, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23674, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23748, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24723, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25097, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26601, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28500, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28742, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32657, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32801, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24736, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25098, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26603, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28207, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28501, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28743, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32802, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35150, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35237, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35383, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35444, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (340277) 33554432, #[(⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07146, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17736, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19410, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19439, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20076, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23509, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23556, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23674, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23748, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22713, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26549, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26601, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32168, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32289, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32657, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32801, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22717, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26550, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26603, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28207, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32802, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30489, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34882, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35150, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35281, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35332, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35383, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35444, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (798925) 67108864, #[(⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07145, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19401, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19912, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20124, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20254, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23509, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23556, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23674, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23748, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27537, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28500, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28742, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32168, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32289, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32657, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32801, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27538, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27665, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28501, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28743, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32802, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34938, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34980, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35237, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35281, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35332, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35383, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35444, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (961987) 33554432, #[(⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07144, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21832, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24527, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v24723, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25097, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22713, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26549, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26601, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27537, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28500, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28742, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32168, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32289, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32657, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32801, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28087, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34693, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30489, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34882, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35150, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34938, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34980, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35237, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35281, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35332, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35383, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35444, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07142 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (789857) 33554432, #[(⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07143, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21847, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove94), (EN.Certificate.SharedKeys.v24528, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove48), (EN.Certificate.SharedKeys.v24736, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25098, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v22717, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26550, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26603, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28207, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27538, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27665, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28501, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28743, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32290, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32658, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32802, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v28087, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34693, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34761, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30489, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34882, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35150, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35181, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34938, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34980, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35206, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35237, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35281, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35332, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35383, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35444, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-68077) 4194304, #[(⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07154, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16801, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17473, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19406, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20078, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19913, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20256, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23558, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24529, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v25099, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26544, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32294, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24529, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove48), (EN.Certificate.SharedKeys.v25099, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26544, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32294, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34694, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34762, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34883, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34981, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35238, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35333, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35445, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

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
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (128575) 67108864, #[(⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17051, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17473, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19437, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20078, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20256, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23677, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24744, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25099, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26599, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28503, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32662, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24744, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25099, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26599, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28503, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32662, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34728, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34762, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35207, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35238, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35384, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35445, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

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
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (326441) 67108864, #[(⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17733, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19406, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19437, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20078, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23510, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23558, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23677, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22711, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26544, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26599, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32294, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32662, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22711, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26544, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26599, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32294, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32662, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30487, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34883, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35282, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35333, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35384, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35445, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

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
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3211485) 67108864, #[(⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07151, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19384, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19913, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20256, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23510, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23558, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23677, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27536, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28503, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32294, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32662, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27536, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28503, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32294, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32662, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34939, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34981, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35207, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35238, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35282, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35333, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35384, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35445, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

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
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07149 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2471047) 67108864, #[(⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07150, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove95), (EN.Certificate.SharedKeys.v21844, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24529, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove40), (EN.Certificate.SharedKeys.v24744, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25099, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22711, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26544, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26599, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27536, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28503, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32294, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32662, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32806, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28096, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34694, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34728, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34762, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30487, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34883, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35151, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35182, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34939, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34981, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35207, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35238, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35282, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35333, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35384, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35445, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-2471047) 67108864, #[(⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3054623) 67108864, #[(⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00605, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01535, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v01786, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v02800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03350, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v02939, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v03475, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03531, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03713, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1475069) 67108864, #[(⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00601, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01667, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove104), (EN.Certificate.SharedKeys.v01786, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v03025, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove105), (EN.Certificate.SharedKeys.v03350, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03065, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove106), (EN.Certificate.SharedKeys.v03475, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove107), (EN.Certificate.SharedKeys.v03713, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1248037) 33554432, #[(⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00598, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v02038, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove108), (EN.Certificate.SharedKeys.v02800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03025, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove105), (EN.Certificate.SharedKeys.v03350, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03095, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03531, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove107), (EN.Certificate.SharedKeys.v03713, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00595 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-395851) 16777216, #[(⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00596, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v02249, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove110), (EN.Certificate.SharedKeys.v02939, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v03065, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove106), (EN.Certificate.SharedKeys.v03475, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03095, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03531, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03606, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove107), (EN.Certificate.SharedKeys.v03713, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1060177) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01536, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04151, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove111), (EN.Certificate.SharedKeys.v04395, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v05687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (EN.Certificate.SharedKeys.v06856, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v05741, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove113), (EN.Certificate.SharedKeys.v06911, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08479, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09403, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07359, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v07984, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove115), (EN.Certificate.SharedKeys.v10795, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove116), (EN.Certificate.SharedKeys.v10139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10826, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11341, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1054465) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01531, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04273, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove119), (EN.Certificate.SharedKeys.v04395, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v06460, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06856, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v06509, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06911, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09403, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v07984, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10795, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove116), (EN.Certificate.SharedKeys.v10581, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10826, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-512867) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01522, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v07159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove17), (EN.Certificate.SharedKeys.v07359, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v07681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v07984, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v09857, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove115), (EN.Certificate.SharedKeys.v10476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10795, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove116), (EN.Certificate.SharedKeys.v09948, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10581, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10826, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11341, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-137439) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01527, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05214, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove25), (EN.Certificate.SharedKeys.v05687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (EN.Certificate.SharedKeys.v06460, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06856, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v08338, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08479, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09403, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09857, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove115), (EN.Certificate.SharedKeys.v10476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10795, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove116), (EN.Certificate.SharedKeys.v11116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11341, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01521 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-711379) 33554432, #[(⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01524, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05305, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove29), (EN.Certificate.SharedKeys.v05741, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove113), (EN.Certificate.SharedKeys.v06509, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06911, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08338, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08479, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09218, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09403, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09948, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10139, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10581, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10826, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11116, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11341, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11526, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11681, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-591213) 67108864, #[(⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07161, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16802, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17474, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19426, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20085, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19915, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20257, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23560, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24516, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v25101, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26576, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28220, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27654, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28730, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32295, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32807, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (EN.Certificate.SharedKeys.v25109, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26587, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28228, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27669, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28747, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32303, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32816, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34685, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34763, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34884, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34982, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35239, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35334, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35446, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-194203) 33554432, #[(⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07160, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17052, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17474, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19464, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20085, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20127, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20257, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23678, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24746, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25101, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26646, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28220, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28488, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28730, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32663, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32807, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24750, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25109, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26649, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28228, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28505, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28747, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32672, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32816, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34763, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35208, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35239, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35385, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35446, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-650187) 67108864, #[(⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07159, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17745, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19426, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19464, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20085, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23512, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23560, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23678, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22733, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26576, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26646, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28220, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32295, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32663, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32807, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26587, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26649, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28228, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32182, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32303, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32672, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32816, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30503, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34884, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35283, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35334, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35385, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35446, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-549939) 16777216, #[(⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07158, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19395, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19915, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20127, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20257, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23512, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23560, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23678, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27654, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28488, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28730, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32295, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32663, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32807, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27527, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27669, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28505, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28747, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32182, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32303, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32672, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32816, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34940, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34982, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35208, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35239, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35283, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35334, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35385, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35446, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (148457) 33554432, #[(⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21822, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24516, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v24746, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25101, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22733, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26576, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26646, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28220, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27654, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28488, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28730, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32295, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32663, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32807, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28074, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34685, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34763, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30503, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34884, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34940, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34982, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35208, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35239, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35283, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35334, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35385, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35446, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07155 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (109081) 16777216, #[(⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21855, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove94), (EN.Certificate.SharedKeys.v24530, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (EN.Certificate.SharedKeys.v24750, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25109, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v22751, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26587, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26649, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28228, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27527, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27669, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28505, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28747, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32182, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32303, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32672, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32816, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v28074, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34685, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34729, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34763, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30503, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34884, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35152, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35183, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34940, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34982, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35208, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35239, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35283, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35334, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35385, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35446, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3166419) 33554432, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00630, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01552, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v01802, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v02834, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v02834, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v03387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03544, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2783309) 33554432, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00627, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01685, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove104), (EN.Certificate.SharedKeys.v01802, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v03044, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove122), (EN.Certificate.SharedKeys.v03387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03044, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove106), (EN.Certificate.SharedKeys.v03387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03623, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove123), (EN.Certificate.SharedKeys.v03726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00623 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3529287) 67108864, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00624, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove124), (EN.Certificate.SharedKeys.v02117, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove108), (EN.Certificate.SharedKeys.v02834, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03044, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove122), (EN.Certificate.SharedKeys.v03387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03544, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03623, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove123), (EN.Certificate.SharedKeys.v03726, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3529287) 67108864, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-328061) 67108864, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01553, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove111), (EN.Certificate.SharedKeys.v04401, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v05699, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (EN.Certificate.SharedKeys.v06869, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v05699, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove113), (EN.Certificate.SharedKeys.v06869, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08485, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09409, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07364, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v07990, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove115), (EN.Certificate.SharedKeys.v10800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove116), (EN.Certificate.SharedKeys.v10118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11348, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-52409) 4194304, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01549, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04280, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove119), (EN.Certificate.SharedKeys.v04401, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v06467, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06869, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v06467, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06869, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v09225, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09409, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v07990, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove116), (EN.Certificate.SharedKeys.v10490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11533, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-644623) 16777216, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01543, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v07165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove17), (EN.Certificate.SharedKeys.v07364, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v07687, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v07990, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v09871, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove115), (EN.Certificate.SharedKeys.v10490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove116), (EN.Certificate.SharedKeys.v09871, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11123, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11348, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11533, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01542 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-285837) 16777216, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01545, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove125), (EN.Certificate.SharedKeys.v05228, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove25), (EN.Certificate.SharedKeys.v05699, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (EN.Certificate.SharedKeys.v06467, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06869, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v08345, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08485, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09225, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09409, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09871, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10118, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove115), (EN.Certificate.SharedKeys.v10490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10800, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove116), (EN.Certificate.SharedKeys.v11123, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11348, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11533, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11688, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-285837) 16777216, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-64087) 4194304, #[(⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07167, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16803, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17475, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19427, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20086, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19916, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20258, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23561, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v25103, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26578, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28221, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27656, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (EN.Certificate.SharedKeys.v25103, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26578, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28221, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27656, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34686, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34764, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34885, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34983, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35240, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35335, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35447, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-50083) 8388608, #[(⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07166, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17053, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17475, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19465, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20086, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20128, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20258, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24747, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25103, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26647, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28221, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24747, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25103, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26647, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28221, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34730, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34764, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35240, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35386, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35447, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3892283) 33554432, #[(⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48052, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07165, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17746, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19427, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19465, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20086, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23513, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23561, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26578, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26647, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28221, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26578, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26647, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28221, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30506, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34885, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35284, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35335, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35386, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35447, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-10740149) 67108864, #[(⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07164, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19396, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19916, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20128, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20258, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23513, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23561, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23679, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27520, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27656, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27520, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27656, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34941, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34983, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35240, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35284, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35335, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35386, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35447, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07162 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-154945) 16777216, #[(⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07163, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove95), (EN.Certificate.SharedKeys.v21828, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24519, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v24747, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25103, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22737, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26578, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26647, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28221, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27520, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27656, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28490, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32175, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32296, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32664, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32808, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28077, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34686, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34730, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34764, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30506, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34885, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35153, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34941, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34983, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35209, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35240, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35284, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35335, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35386, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35447, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-154945) 16777216, #[(⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1928241) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00650, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01593, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove104), (EN.Certificate.SharedKeys.v01814, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v02876, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove105), (EN.Certificate.SharedKeys.v03403, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03015, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove126), (EN.Certificate.SharedKeys.v03487, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03576, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove107), (EN.Certificate.SharedKeys.v03740, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1847301) 67108864, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00654, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01588, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v01814, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v02867, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03403, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03006, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v03487, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03564, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03740, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1313465) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00647, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v02055, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove108), (EN.Certificate.SharedKeys.v02867, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v02876, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove105), (EN.Certificate.SharedKeys.v03403, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v03113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03564, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03576, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove107), (EN.Certificate.SharedKeys.v03740, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00644 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1496121) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00645, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v02266, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove110), (EN.Certificate.SharedKeys.v03006, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v03015, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove126), (EN.Certificate.SharedKeys.v03487, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove101), (EN.Certificate.SharedKeys.v03113, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03564, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03576, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove107), (EN.Certificate.SharedKeys.v03740, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-10881) 4194304, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01594, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove111), (EN.Certificate.SharedKeys.v04413, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v05720, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (EN.Certificate.SharedKeys.v06883, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v05774, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove113), (EN.Certificate.SharedKeys.v06930, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08501, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09426, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07370, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v08004, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10813, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10866, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11719, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (396885) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01589, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v04293, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove119), (EN.Certificate.SharedKeys.v04413, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove2), (EN.Certificate.SharedKeys.v06481, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06883, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v06537, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06930, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v09245, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09426, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v07694, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v08004, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v10504, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10813, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v10602, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10866, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11564, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11719, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (536923) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01580, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v07172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove17), (EN.Certificate.SharedKeys.v07370, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove114), (EN.Certificate.SharedKeys.v07694, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove9), (EN.Certificate.SharedKeys.v08004, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove10), (EN.Certificate.SharedKeys.v09878, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10504, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10813, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v09962, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10602, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10866, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11564, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11719, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (42821) 4194304, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01585, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05242, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove25), (EN.Certificate.SharedKeys.v05720, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove112), (EN.Certificate.SharedKeys.v06481, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove3), (EN.Certificate.SharedKeys.v06883, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove4), (EN.Certificate.SharedKeys.v08365, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08501, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09245, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09426, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09878, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove19), (EN.Certificate.SharedKeys.v10126, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove20), (EN.Certificate.SharedKeys.v10504, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove11), (EN.Certificate.SharedKeys.v10813, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove12), (EN.Certificate.SharedKeys.v11157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11564, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11719, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01579 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (969079) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01582, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v05333, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove29), (EN.Certificate.SharedKeys.v05774, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove113), (EN.Certificate.SharedKeys.v06537, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove5), (EN.Certificate.SharedKeys.v06930, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove6), (EN.Certificate.SharedKeys.v08365, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove27), (EN.Certificate.SharedKeys.v08501, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove28), (EN.Certificate.SharedKeys.v09245, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove7), (EN.Certificate.SharedKeys.v09426, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove8), (EN.Certificate.SharedKeys.v09962, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove21), (EN.Certificate.SharedKeys.v10172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove117), (EN.Certificate.SharedKeys.v10602, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove13), (EN.Certificate.SharedKeys.v10866, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove118), (EN.Certificate.SharedKeys.v11157, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove23), (EN.Certificate.SharedKeys.v11382, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove24), (EN.Certificate.SharedKeys.v11564, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove15), (EN.Certificate.SharedKeys.v11719, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-193323) 67108864, #[(⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07174, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v16805, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove32), (EN.Certificate.SharedKeys.v17476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19429, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v20088, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v19917, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20260, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23562, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23755, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v25104, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26579, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v28223, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27657, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28734, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32297, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24534, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (EN.Certificate.SharedKeys.v25111, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26589, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v28231, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27671, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28750, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32305, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34689, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34766, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v34889, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34987, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35243, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35336, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35448, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3117551) 67108864, #[(⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07173, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17042, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove64), (EN.Certificate.SharedKeys.v17476, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove33), (EN.Certificate.SharedKeys.v19460, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20088, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v20129, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20260, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23680, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23755, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v24724, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25104, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v26634, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28223, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v28492, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28734, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32666, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v24738, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25111, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v26644, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28231, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v28508, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28750, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32675, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34766, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v35156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35212, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35243, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35448, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-524347) 16777216, #[(⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07172, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v17747, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove80), (EN.Certificate.SharedKeys.v19429, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove34), (EN.Certificate.SharedKeys.v19460, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove65), (EN.Certificate.SharedKeys.v20088, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove35), (EN.Certificate.SharedKeys.v23514, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23562, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23680, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23755, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v22734, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26579, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26634, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28223, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v32176, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32297, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32666, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v22752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26589, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26644, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28231, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v32184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32305, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32675, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v30504, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34889, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v35285, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35336, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35448, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-663981) 33554432, #[(⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7152, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07171, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v19398, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove88), (EN.Certificate.SharedKeys.v19917, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove36), (EN.Certificate.SharedKeys.v20129, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove66), (EN.Certificate.SharedKeys.v20260, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove37), (EN.Certificate.SharedKeys.v23514, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove81), (EN.Certificate.SharedKeys.v23562, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove38), (EN.Certificate.SharedKeys.v23680, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove67), (EN.Certificate.SharedKeys.v23755, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove39), (EN.Certificate.SharedKeys.v27524, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27657, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28492, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28734, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32176, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32297, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32666, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v27532, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27671, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28508, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28750, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32305, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32675, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v34945, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34987, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35212, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35243, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35285, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35336, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35448, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (18225) 8388608, #[(⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07170, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21823, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove92), (EN.Certificate.SharedKeys.v24521, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove120), (EN.Certificate.SharedKeys.v24724, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove68), (EN.Certificate.SharedKeys.v25104, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove41), (EN.Certificate.SharedKeys.v22734, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove82), (EN.Certificate.SharedKeys.v26579, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove42), (EN.Certificate.SharedKeys.v26634, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove69), (EN.Certificate.SharedKeys.v28223, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove43), (EN.Certificate.SharedKeys.v27524, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove89), (EN.Certificate.SharedKeys.v27657, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove44), (EN.Certificate.SharedKeys.v28492, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove70), (EN.Certificate.SharedKeys.v28734, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove45), (EN.Certificate.SharedKeys.v32176, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove83), (EN.Certificate.SharedKeys.v32297, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove46), (EN.Certificate.SharedKeys.v32666, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove71), (EN.Certificate.SharedKeys.v32810, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove47), (EN.Certificate.SharedKeys.v28075, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34689, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34766, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30504, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34889, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34945, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34987, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35212, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35243, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35285, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35336, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35448, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07168 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (804281) 33554432, #[(⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59126, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59131, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v07169, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove31), (EN.Certificate.SharedKeys.v21856, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove94), (EN.Certificate.SharedKeys.v24534, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove121), (EN.Certificate.SharedKeys.v24738, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove72), (EN.Certificate.SharedKeys.v25111, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove49), (EN.Certificate.SharedKeys.v22752, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove84), (EN.Certificate.SharedKeys.v26589, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove50), (EN.Certificate.SharedKeys.v26644, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove73), (EN.Certificate.SharedKeys.v28231, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove51), (EN.Certificate.SharedKeys.v27532, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove90), (EN.Certificate.SharedKeys.v27671, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove52), (EN.Certificate.SharedKeys.v28508, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove74), (EN.Certificate.SharedKeys.v28750, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove53), (EN.Certificate.SharedKeys.v32184, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove85), (EN.Certificate.SharedKeys.v32305, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove54), (EN.Certificate.SharedKeys.v32675, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove75), (EN.Certificate.SharedKeys.v32819, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove55), (EN.Certificate.SharedKeys.v28075, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove93), (EN.Certificate.SharedKeys.v34689, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove56), (EN.Certificate.SharedKeys.v34732, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove76), (EN.Certificate.SharedKeys.v34766, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove57), (EN.Certificate.SharedKeys.v30504, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove86), (EN.Certificate.SharedKeys.v34889, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove58), (EN.Certificate.SharedKeys.v35156, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove77), (EN.Certificate.SharedKeys.v35187, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove59), (EN.Certificate.SharedKeys.v34945, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove91), (EN.Certificate.SharedKeys.v34987, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove60), (EN.Certificate.SharedKeys.v35212, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove78), (EN.Certificate.SharedKeys.v35243, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove61), (EN.Certificate.SharedKeys.v35285, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove87), (EN.Certificate.SharedKeys.v35336, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove62), (EN.Certificate.SharedKeys.v35387, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove79), (EN.Certificate.SharedKeys.v35448, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-17726011) 67108864, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00670, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01614, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove127), (EN.Certificate.SharedKeys.v01826, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v02973, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove105), (EN.Certificate.SharedKeys.v03432, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v02918, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove126), (EN.Certificate.SharedKeys.v03437, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove128), (EN.Certificate.SharedKeys.v03597, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove129), (EN.Certificate.SharedKeys.v03753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (4267193) 67108864, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00674, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v01609, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove0), (EN.Certificate.SharedKeys.v01826, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove97), (EN.Certificate.SharedKeys.v02909, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove98), (EN.Certificate.SharedKeys.v03432, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove99), (EN.Certificate.SharedKeys.v02964, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v03437, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove128), (EN.Certificate.SharedKeys.v03585, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00664 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-7635841) 16777216, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00665, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove96), (EN.Certificate.SharedKeys.v02138, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove130), (EN.Certificate.SharedKeys.v02964, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove100), (EN.Certificate.SharedKeys.v02918, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove126), (EN.Certificate.SharedKeys.v03437, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove128), (EN.Certificate.SharedKeys.v03166, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove109), (EN.Certificate.SharedKeys.v03585, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove102), (EN.Certificate.SharedKeys.v03597, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove129), (EN.Certificate.SharedKeys.v03753, EN.Certificate.ReplayDegreeMaskMoves.Rows08448.maskMove103)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08496
end
