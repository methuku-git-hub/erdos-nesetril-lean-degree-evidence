module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-361197) 33554432, #[(⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00754, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04696, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04753, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04991, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05215, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05413, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05543, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06210, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06462, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07013, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07131, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07409, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07499, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07567, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07651, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07824, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08024, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-361197) 33554432, #[(⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5696931) 67108864, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03902, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15964, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16032, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16282, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16466, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16333, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16557, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17679, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17794, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16729, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16948, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18127, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18521, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18224, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18642, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19062, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19560, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16729, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16948, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18127, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18521, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18224, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18642, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19062, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19560, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19400, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19462, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20018, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20092, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20121, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20194, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20264, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20351, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-558739) 67108864, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03901, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16015, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16032, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16415, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16466, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16510, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16557, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17767, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17794, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16903, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16948, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18431, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18521, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18612, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18642, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19560, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16903, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16948, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18431, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18521, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18612, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18642, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19560, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18982, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19462, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20053, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20092, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20155, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20194, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20303, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20351, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1358351) 33554432, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03900, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16214, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16282, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16415, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16466, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17653, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17679, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17767, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17794, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18055, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18127, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18431, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18521, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19017, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19062, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19560, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18055, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18127, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18431, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18521, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19017, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19062, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19560, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19998, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20018, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20053, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20092, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20225, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20264, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20303, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20351, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-6457381) 67108864, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03899, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16244, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16333, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16510, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16557, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17653, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17679, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17767, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17794, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18200, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18224, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18612, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18642, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19017, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19062, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19560, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18200, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18224, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18612, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18642, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19017, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19062, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19560, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20103, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20121, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20155, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20194, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20225, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20264, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20303, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20351, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-287661) 33554432, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03898, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16679, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16729, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16903, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16948, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18055, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18127, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18431, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18521, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18200, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18224, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18612, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18642, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19017, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19062, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19560, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18934, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19400, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18982, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19462, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19998, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20018, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20053, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20092, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20103, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20121, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20155, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20194, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20225, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20264, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20303, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20351, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-287661) 33554432, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3270317) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00063, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00153, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00349, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00354, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00624, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1245289) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00058, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00206, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00354, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00503, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00624, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3669041) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00060, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00201, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00349, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00503, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00624, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-842675) 33554432, #[(⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00212, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00783, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01158, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01328, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02082, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01875, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02118, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02659, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03046, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (3861909) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 58, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00205, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01037, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01328, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01861, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02082, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02537, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02659, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02700, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03046, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3553123) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00208, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00794, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01158, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01861, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02082, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01337, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02118, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02700, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03046, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (4237319) 33554432, #[(⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00204, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01044, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v01875, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01337, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02118, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02537, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02659, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02700, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03046, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (65217) 1048576, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01038, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03909, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04228, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05086, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05840, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05427, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06269, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08245, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08725, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06042, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06373, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08628, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08898, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09547, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09718, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09993, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10190, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1003025) 33554432, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01037, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03959, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04228, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05183, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05840, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05979, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06269, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08549, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08725, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05476, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06373, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08327, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08898, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09610, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09718, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10041, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10190, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2119411) 33554432, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01036, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04718, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v05086, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05183, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05840, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07034, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08245, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08549, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08725, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07052, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08628, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08327, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08898, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09787, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09993, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10041, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10190, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-6898075) 33554432, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01035, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04949, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05427, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05979, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06269, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v07034, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08245, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08549, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08725, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09500, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09547, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09610, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09718, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09787, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09993, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10041, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10190, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3691301) 67108864, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01034, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04964, ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩), (EN.Certificate.SharedKeys.v06042, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05476, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06373, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07052, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08628, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08327, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08898, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09500, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09547, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09610, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09718, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09787, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09993, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10041, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10190, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (12871523) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00153, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00741, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v00907, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00914, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01544, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00958, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v01558, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01563, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01794, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (8593921) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00144, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00775, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v00914, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v01296, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01544, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01315, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01563, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01713, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01794, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (678575) 8388608, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00147, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00768, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v00907, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01296, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01544, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01310, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01558, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01713, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01794, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (277399) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00142, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00824, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v00958, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (EN.Certificate.SharedKeys.v01310, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01558, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01315, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01563, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v01713, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01794, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-5098475) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00783, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03803, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v03982, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04084, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04574, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04759, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05229, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05550, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06469, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04766, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05236, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05557, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06476, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07138, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07506, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07658, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08031, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (4981461) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00774, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03908, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04084, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04500, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04574, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05419, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05550, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06217, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06469, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05425, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v05557, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06224, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06476, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07574, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07658, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07831, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08031, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (370819) 16777216, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00778, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03879, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03982, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04500, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04574, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04996, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05229, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06217, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06469, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05003, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05236, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06224, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06476, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07416, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07506, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07831, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08031, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-327) 524288, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00773, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04703, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04759, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04996, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05229, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05419, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05550, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06217, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06469, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07020, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07138, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07416, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07506, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07574, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07658, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07831, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08031, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-175435) 16777216, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00772, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04708, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v04766, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05003, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05236, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05425, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v05557, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06224, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06476, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07020, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07138, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07416, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07506, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07574, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07658, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07831, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08031, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3083585) 33554432, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03909, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15965, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16034, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16284, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16468, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16335, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17681, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17795, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16724, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16942, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18128, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18522, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18225, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18643, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19063, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19561, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16730, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16949, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18129, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18523, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18226, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18644, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19064, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19562, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19397, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19459, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20019, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20093, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20122, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20195, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20265, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20352, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2099371) 67108864, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03908, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16016, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16034, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16416, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16468, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16511, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17768, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17795, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16897, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16942, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18432, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18522, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18613, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18643, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19506, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19561, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16904, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16949, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18433, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18523, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18614, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18644, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19507, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19562, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18979, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19459, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20054, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20093, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20156, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20195, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20352, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (3649469) 33554432, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03907, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16215, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16284, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16416, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16468, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17654, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17681, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17768, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17795, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18056, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18128, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18432, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18522, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19018, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19063, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19506, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19561, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18057, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18129, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18433, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18523, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19019, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19064, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19507, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19562, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19999, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20019, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20054, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20093, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20226, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20265, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20352, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1045069) 33554432, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03906, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16245, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16335, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16511, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17654, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17681, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17768, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17795, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18201, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18225, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18613, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18643, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19018, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19063, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19506, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19561, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18202, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18226, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18614, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18644, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19019, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19064, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19507, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19562, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20104, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20122, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20156, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20195, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20226, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20265, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20352, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2250563) 67108864, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03905, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16674, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16724, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16897, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16942, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18056, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18128, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18432, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18522, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18201, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18225, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18613, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18643, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19018, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19063, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19506, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19561, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18931, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19397, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18979, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19459, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19999, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20019, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20054, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20093, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20104, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20122, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20156, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20195, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20226, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20265, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20352, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (283177) 33554432, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03904, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16680, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16730, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16904, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16949, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18057, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18129, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18433, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18523, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18202, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18226, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18614, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18644, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19019, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19064, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19507, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19562, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18931, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19397, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18979, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19459, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19999, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20019, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20054, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20093, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20104, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20122, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20156, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20195, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20226, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20265, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20304, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20352, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (971) 33554432, #[(⟨3, 3, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 3]⟩, -1), (⟨4, 13, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00054, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00197, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00345, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00494, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00615, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2152965) 67108864, #[(⟨3, 3, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 1, #[0, 2, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00055, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00192, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00340, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00494, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (EN.Certificate.SharedKeys.v00615, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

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
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-4572755) 67108864, #[(⟨3, 3, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 7, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00061, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00149, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00340, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v00345, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (EN.Certificate.SharedKeys.v00615, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-708977) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 0, 3]⟩, -1), (⟨5, 58, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00183, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01050, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v01873, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01344, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02112, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02528, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02643, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02705, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03036, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1410159) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00192, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00792, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01143, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01850, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02067, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01344, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02112, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02705, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03036, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1628167) 33554432, #[(⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00202, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00770, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01143, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01311, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02067, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01873, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02112, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02643, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03036, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1884007) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00186, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01020, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01311, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01850, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02067, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02528, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02643, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02705, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03036, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (3474475) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00197, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00799, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01152, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01856, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02076, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01349, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02124, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02714, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03041, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2682297) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 58, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00192, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01051, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v01882, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01349, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02124, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02529, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02645, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02714, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03041, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2000539) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00207, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00777, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01152, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01316, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02076, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01882, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02124, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02645, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03041, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (4144105) 33554432, #[(⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00194, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01025, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01316, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01856, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02076, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02529, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02645, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02714, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03041, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1137147) 33554432, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01050, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03915, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04233, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05093, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05845, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05991, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06289, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08561, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08751, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05448, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06290, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08259, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08753, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09573, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09723, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10000, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10195, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-458867) 16777216, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01051, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03914, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04233, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05092, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05845, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05446, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06289, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08255, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08751, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05992, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06290, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08562, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08753, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09571, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09723, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09999, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10195, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-231997) 33554432, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01049, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04704, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v05092, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05093, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05845, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07019, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08255, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08561, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08751, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07021, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08562, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08259, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08753, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09766, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09999, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10000, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10195, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (796485) 67108864, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01047, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04967, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v05992, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05448, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06290, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07021, ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩), (EN.Certificate.SharedKeys.v08562, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08259, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (EN.Certificate.SharedKeys.v08753, ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09497, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09571, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09573, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09723, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09766, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09999, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10000, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10195, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2234851) 33554432, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01048, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04965, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05446, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05991, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06289, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v07019, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08255, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v08561, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08751, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09497, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09571, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09573, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09723, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09766, ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩), (EN.Certificate.SharedKeys.v09999, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10000, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10195, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1322311) 33554432, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00799, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03808, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v03994, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04090, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04586, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04772, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05250, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05578, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06504, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04772, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05250, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05578, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06504, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07151, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07524, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07675, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08037, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1351423) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 956, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00792, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03914, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04090, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04506, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04586, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05446, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05578, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06252, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06504, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05446, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v05578, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06252, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06504, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07591, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07675, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07837, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08037, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1464645) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00795, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03878, ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v03994, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04506, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04586, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05002, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05250, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06252, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06504, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05002, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v05250, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06252, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06504, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07434, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07524, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07837, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08037, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨29, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1743197) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00791, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04715, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v04772, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05002, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (EN.Certificate.SharedKeys.v05250, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05446, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v05578, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06252, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06504, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07033, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07151, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07434, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07524, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07591, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07675, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07837, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08037, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (1743197) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1958753) 67108864, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03915, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15966, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16035, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16285, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16469, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16338, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16561, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17683, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17799, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16731, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16951, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18130, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18525, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18230, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18649, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19068, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19567, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16731, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16951, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18130, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18525, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18230, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18649, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19068, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19567, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19384, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19446, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20022, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20094, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20126, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20196, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20266, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20353, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (2431051) 67108864, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03914, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16017, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16035, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16417, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16469, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16513, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16561, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17770, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17799, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16905, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16951, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18435, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18525, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18619, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18649, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19512, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19567, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16905, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16951, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18435, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18525, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18619, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18649, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19512, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19567, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18971, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19446, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20055, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20094, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20157, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20196, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20305, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20353, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (623063) 8388608, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03913, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16216, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16285, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16417, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16469, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17655, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17683, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17770, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17799, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18058, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18130, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18435, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18525, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19023, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19068, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19512, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19567, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18058, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18130, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18435, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18525, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19023, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19068, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19512, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19567, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20002, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20022, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20055, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20094, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20227, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20266, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20305, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20353, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-56793) 16777216, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03912, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16248, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16338, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16513, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16561, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17655, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17683, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17770, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17799, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18206, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18230, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18619, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18649, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19023, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19068, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19512, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19567, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18206, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18230, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18619, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18649, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19023, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19068, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19512, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19567, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20108, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20126, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20157, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20196, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20227, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20266, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20305, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20353, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-264463) 16777216, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v03911, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16681, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16731, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16905, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16951, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18058, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18130, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18435, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18525, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18206, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18230, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18619, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18649, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19023, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19068, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19512, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19567, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18923, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19384, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v18971, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19446, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20002, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20022, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20055, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20094, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20108, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20126, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20157, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20196, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20227, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20266, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20305, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20353, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-264463) 16777216, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1628223) 33554432, #[(⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 0, 3]⟩, -1), (⟨5, 58, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00253, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01072, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v01926, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01402, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02186, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02550, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02753, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v02760, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03078, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (804989) 16777216, #[(⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00258, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00848, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01261, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01919, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02183, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01402, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (EN.Certificate.SharedKeys.v02186, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02760, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (EN.Certificate.SharedKeys.v03078, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows01968
end
