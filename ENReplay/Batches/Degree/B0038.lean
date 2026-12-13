module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P021

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-384519) 33554432, #[(⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00991, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04054, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04202, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04623, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04687, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05670, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05814, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06808, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07008, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05670, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05814, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v06808, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07008, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07864, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08064, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08135, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08225, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-147145) 67108864, #[(⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00992, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04053, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04201, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04623, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04687, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05667, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05811, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06808, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07008, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05667, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05811, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06808, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07008, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07863, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08063, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08135, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08225, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-295017) 67108864, #[(⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00990, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04849, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04897, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05667, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05811, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05670, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05814, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06808, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07008, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07294, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07404, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07863, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08063, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07864, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08064, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08135, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08225, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-295017) 67108864, #[(⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-906425) 67108864, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04055, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15988, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16061, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16327, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16503, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16373, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16613, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17714, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17845, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16767, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17008, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18190, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18602, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18275, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18707, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19723, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16767, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17008, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18190, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18602, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18275, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18707, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19195, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19723, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19411, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19481, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20100, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20411, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20204, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20461, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20547, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20653, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1621003) 67108864, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04054, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16025, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩), (EN.Certificate.SharedKeys.v16061, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16456, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16503, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16547, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16613, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17813, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17845, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16924, ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v17008, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18502, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18602, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18672, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18707, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19657, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19723, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16924, ⟨#[1, 0, 4, 6, 5, 2, 3], #[1, 0, 5, 6, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v17008, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18502, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18602, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18672, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18707, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19657, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19723, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18999, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19481, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20382, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20411, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20434, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20461, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20595, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20653, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (62713) 33554432, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04053, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16240, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16327, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16456, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16503, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17691, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17714, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17813, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17845, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18109, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18190, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18502, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18602, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19140, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19657, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19723, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18109, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18190, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18502, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18602, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19140, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19195, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19657, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19723, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20061, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20100, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20382, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20411, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20499, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20547, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20595, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20653, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-66489) 33554432, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04052, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16303, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16373, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16547, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16613, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17691, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17714, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17813, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17845, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18246, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18275, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18672, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18707, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19140, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19657, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19723, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18246, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18275, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18672, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18707, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19140, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19195, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19657, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19723, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20165, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20204, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20434, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20461, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20499, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20547, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20595, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20653, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-8405) 33554432, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04051, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16716, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16767, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16924, ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v17008, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18109, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18190, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18502, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18602, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18246, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18275, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18672, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18707, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19140, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19195, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19657, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19723, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18944, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19411, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18999, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19481, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20061, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20100, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20382, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20411, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20165, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20204, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20434, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20461, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20499, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20547, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20595, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20653, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-8405) 33554432, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-4960501) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00337, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01197, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01571, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02074, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02313, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02655, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02952, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03131, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03377, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-222411) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00353, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00913, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01488, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01571, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02313, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02438, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02821, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02952, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03377, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (90967) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00343, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01150, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01488, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02074, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02313, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02567, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02821, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03131, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03377, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-292849) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00336, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01869, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02438, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02567, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02821, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02655, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02952, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03131, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03377, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-499111) 67108864, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01197, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04061, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04290, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05380, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05923, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06116, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06520, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08724, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08980, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05657, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06626, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08451, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09061, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09719, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10257, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10717, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1562913) 67108864, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01202, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04009, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04290, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05281, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05923, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05593, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06520, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08402, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08980, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06181, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06626, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08851, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09061, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09676, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10257, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10667, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows02432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-162783) 33554432, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01196, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04918, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05281, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05380, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05923, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08242, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08402, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08724, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08980, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08307, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08851, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08451, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09061, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10384, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10667, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10717, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1111037) 67108864, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01194, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05191, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06181, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05657, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06626, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08307, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08851, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08451, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09061, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09546, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09676, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09719, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10257, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10384, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10667, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10717, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2455757) 67108864, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01195, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05119, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05593, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06116, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06520, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08242, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08402, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08724, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08980, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09546, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09676, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09719, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10257, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10384, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10667, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10717, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10902, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-14889) 1048576, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04061, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15989, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16063, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16328, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16505, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16371, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16611, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17715, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17846, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16768, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17009, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18191, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18603, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18272, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18704, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19724, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16768, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17009, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18191, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18603, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18272, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18704, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19196, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19724, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19412, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19482, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20101, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20412, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20203, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20462, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-427409) 67108864, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04060, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16026, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩), (EN.Certificate.SharedKeys.v16063, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16458, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16505, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16545, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16611, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17814, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17846, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16925, ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v17009, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18503, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18603, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18669, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18704, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19658, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19724, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16925, ⟨#[1, 0, 4, 6, 5, 2, 3], #[1, 0, 5, 6, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v17009, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18503, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18603, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18669, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18704, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19658, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19724, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19000, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19482, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20383, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20412, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20435, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20462, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20596, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (165415) 16777216, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04059, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16241, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16328, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16458, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16505, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17692, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17715, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17814, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17846, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18110, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18191, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18503, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18603, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19141, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19658, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19724, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18110, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18191, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18503, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18603, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19141, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19196, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19658, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19724, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20062, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20101, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20383, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20412, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20500, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20596, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (702589) 67108864, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04058, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16300, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16371, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16545, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16611, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17692, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17715, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17814, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17846, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18243, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18272, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18669, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18704, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19141, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19658, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19724, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18243, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18272, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18669, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18704, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19141, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19196, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19658, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19724, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20164, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20203, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20435, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20462, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20500, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20596, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-330509) 16777216, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04057, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16717, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16768, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16925, ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v17009, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18110, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18191, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18503, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18603, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18243, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18272, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18669, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18704, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19141, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19196, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19658, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19724, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18945, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19412, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19000, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19482, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20062, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20101, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20383, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20412, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20164, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20203, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20435, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20462, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20500, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20548, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20596, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-330509) 16777216, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-203251) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00407, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01252, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01630, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02158, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02366, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02634, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02938, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03223, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03469, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-287143) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00416, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00950, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01625, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01630, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02366, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02425, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02926, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02938, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03469, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-837685) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00410, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01247, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01625, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02158, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02366, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02622, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02926, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03223, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03469, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-281589) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00406, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01837, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02425, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02622, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02926, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02634, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02938, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03223, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03469, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1972345) 67108864, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01252, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04067, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04312, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05394, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05952, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06141, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06555, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08766, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09006, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05650, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06619, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08471, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09081, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09712, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10252, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10724, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10921, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2616621) 67108864, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01257, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04028, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04312, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05344, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05952, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05621, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06555, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08422, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09006, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06168, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06619, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08872, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09081, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09671, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10252, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10688, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10921, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (477635) 16777216, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01251, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04929, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05344, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05394, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05952, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08277, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08422, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08766, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09006, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08319, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08872, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08471, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09081, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10403, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10688, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10724, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10921, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows02448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1426385) 67108864, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01249, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05177, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06168, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05650, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06619, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08319, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08872, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08471, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09081, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09539, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09671, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09712, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10252, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10403, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10688, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10724, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10921, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2072153) 33554432, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01250, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05147, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05621, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06141, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06555, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08277, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08422, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08766, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09006, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09539, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09671, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09712, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10252, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10403, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10688, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10724, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10921, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2483971) 67108864, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04067, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15990, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16064, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16507, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16370, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16610, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17718, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17849, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16770, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17011, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18194, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18606, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18271, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18703, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19725, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16770, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17011, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18194, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18606, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18271, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18703, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19197, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19725, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19417, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19487, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20102, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20413, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20202, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20461, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20549, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20655, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1210327) 33554432, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04066, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16029, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩), (EN.Certificate.SharedKeys.v16064, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16463, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16507, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16543, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16610, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17817, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17849, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16929, ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v17011, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18506, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18606, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18668, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18703, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19659, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19725, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16929, ⟨#[1, 0, 4, 6, 5, 2, 3], #[1, 0, 5, 6, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v17011, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18506, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18606, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18668, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18703, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19659, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19725, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19004, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19487, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20384, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20413, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20434, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20461, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20597, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20655, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1198101) 67108864, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04065, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16242, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16330, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16463, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16507, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17694, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17718, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17817, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17849, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18113, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18194, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18506, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18606, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19142, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19659, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19725, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18113, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18194, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18506, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18606, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19142, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19197, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19659, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19725, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20063, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20102, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20384, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20413, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20501, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20549, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20597, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20655, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (107447) 4194304, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04064, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16298, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16370, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16543, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16610, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17694, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17718, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17817, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17849, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18242, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18271, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18668, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18703, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19142, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19659, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19725, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18242, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18271, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18668, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18703, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19142, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19197, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19659, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19725, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20163, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20202, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20434, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20461, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20501, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20549, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20597, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20655, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (2458987) 67108864, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04063, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16719, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16770, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16929, ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v17011, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18113, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18194, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18506, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18606, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18242, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18271, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18668, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18703, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19142, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19197, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19659, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19725, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18949, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19417, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19004, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19487, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20063, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20102, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20384, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20413, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20163, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20202, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20434, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20461, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20501, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20549, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20597, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20655, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (2458987) 67108864, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (198373) 8388608, #[(⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00479, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01292, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02563, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02640, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03098, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01709, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03109, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03233, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03608, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (104817) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00478, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01423, ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02625, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02777, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v03220, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01709, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03109, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03233, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03608, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1486743) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00488, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01281, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01700, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02563, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03098, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02625, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03220, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03109, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03608, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-8489167) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00484, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01418, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01700, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02640, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03098, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02777, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v03220, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03233, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03608, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1280051) 67108864, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01292, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04073, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05496, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06661, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05545, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06715, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08343, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09223, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07251, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09861, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09910, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10536, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11001, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2739853) 33554432, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01291, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04215, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04323, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06213, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06661, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06262, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06715, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09093, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09223, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07600, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10280, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10313, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10536, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11201, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1837339) 67108864, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01290, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04993, ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05496, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06213, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06661, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07410, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08343, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09093, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09223, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09746, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09861, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10280, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10932, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11001, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11201, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1532215) 33554432, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01289, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05018, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05545, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06262, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06715, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07410, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08343, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09093, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09223, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09764, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09910, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10313, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10536, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10932, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11001, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11201, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows02464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1120619) 16777216, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01288, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07043, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07251, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07600, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07787, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09746, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09861, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10280, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09764, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09910, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10313, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10536, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10932, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11001, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11201, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11426, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1723083) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04073, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15991, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16347, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16354, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16624, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17698, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17873, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16821, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18307, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18746, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18315, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18755, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16821, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18307, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18746, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18315, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18755, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19909, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19958, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20244, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20251, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20519, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20675, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20747, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1936033) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04072, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16032, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16065, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16550, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16557, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16624, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17851, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17873, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17117, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18709, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18746, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18755, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17117, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18709, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18746, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18755, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19940, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19958, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20463, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20519, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20710, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20747, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2964403) 33554432, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04071, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16260, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16347, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16550, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16616, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17667, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17698, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17851, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17873, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18277, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18307, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18709, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18746, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19198, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18277, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18307, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18709, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18746, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19198, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20244, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20463, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20656, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20675, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20710, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20747, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-707345) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04070, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16266, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16354, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16557, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16624, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17667, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17698, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17851, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17873, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18282, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18315, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18755, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19198, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18282, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18315, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18755, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19198, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20212, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20251, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20519, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20656, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20675, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20710, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20747, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-248727) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04069, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16778, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16821, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17117, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17179, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18277, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18307, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18709, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18746, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18282, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18315, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18755, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19198, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19232, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19726, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19768, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19895, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19909, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19940, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19958, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20244, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20463, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20511, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20212, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20251, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20471, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20519, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20656, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20675, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20710, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20747, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-248727) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1167239) 16777216, #[(⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00512, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01308, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01725, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02585, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03146, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02585, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03146, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03156, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03626, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3772365) 67108864, #[(⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00511, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01440, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01725, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02701, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03146, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02701, ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩), (EN.Certificate.SharedKeys.v03146, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03236, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03626, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2142487) 67108864, #[(⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00510, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01339, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02585, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02701, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03146, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01732, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03156, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03236, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03626, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2142487) 67108864, #[(⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-162609) 33554432, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01308, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04078, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04329, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05503, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06674, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05503, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06674, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08349, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09229, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07256, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07793, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09868, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10487, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09868, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10487, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11007, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11432, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-95051) 2097152, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01307, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04221, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04329, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06220, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06674, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06220, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06674, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09098, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09229, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07606, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07793, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10287, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10487, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10287, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10487, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11207, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11432, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (757289) 67108864, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01306, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05000, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05503, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06220, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06674, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07423, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08349, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09098, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09229, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09753, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09868, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10287, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10487, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10938, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11007, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11207, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11432, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (757289) 67108864, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4258139) 33554432, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01305, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07049, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07256, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07606, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07793, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09753, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09868, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10287, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10487, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09753, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09868, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10287, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10487, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10938, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11007, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11207, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11432, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows02480
end
