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
public import ENReplay.Keys.P001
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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-28061) 8388608, #[(⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00911, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04798, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v04870, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05513, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05714, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05593, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05756, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06678, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06878, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07229, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07339, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07726, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07926, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07759, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07959, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08081, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08171, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-157545) 33554432, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04010, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15981, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16053, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16313, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16493, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17707, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17833, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16753, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16987, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18173, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18577, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18262, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18689, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19682, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16759, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16994, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18174, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18578, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18263, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18690, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19164, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19683, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19428, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19498, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20080, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20400, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20182, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20450, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20540, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20646, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (90379) 67108864, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04009, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16026, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16053, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16445, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16493, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16534, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17795, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17833, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16918, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16987, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18477, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18577, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18643, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18689, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19616, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19682, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16925, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16994, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18478, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18578, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18651, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18690, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19617, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19683, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19010, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19498, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20371, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20400, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20423, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20450, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20646, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-559451) 33554432, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04008, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16232, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16313, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16445, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16493, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17681, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17707, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17795, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17833, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18092, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18173, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18477, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18577, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19616, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19682, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18093, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18174, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18478, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18578, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19164, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19617, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19683, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20041, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20080, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20371, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20400, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20492, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20540, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20646, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-322471) 33554432, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04007, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16289, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16361, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16534, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16595, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17681, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17707, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17795, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17833, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18225, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18262, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18643, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18689, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19616, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19682, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18232, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18263, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18651, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18690, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19164, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19617, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19683, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20143, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20182, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20423, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20450, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20492, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20540, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20646, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-849271) 33554432, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04006, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16702, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16753, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16918, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16987, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18092, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18173, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18477, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18577, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18225, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18262, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18643, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18689, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19108, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19163, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19616, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19682, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18955, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19428, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19010, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19498, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20041, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20080, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20371, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20400, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20143, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20182, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20423, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20450, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20492, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20540, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20646, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-354271) 67108864, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04005, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16708, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16759, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16925, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16994, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18093, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18174, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18478, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18578, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18232, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18263, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18651, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18690, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19109, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19164, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19617, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19683, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18955, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19428, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19010, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19498, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20041, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20080, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20371, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20400, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20143, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20182, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20423, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20450, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20492, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20540, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20588, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20646, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (270851) 16777216, #[(⟨3, 7, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 3]⟩, -1), (⟨4, 15, 0, 3, #[2, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00098, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00395, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (EN.Certificate.SharedKeys.v00558, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00657, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00705, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (18789) 16777216, #[(⟨3, 7, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 7, 0, 1, #[0, 2, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00099, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00388, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (EN.Certificate.SharedKeys.v00555, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00657, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (EN.Certificate.SharedKeys.v00705, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 1, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1100527) 67108864, #[(⟨3, 7, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 15, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00105, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (EN.Certificate.SharedKeys.v00316, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00555, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00558, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v00705, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-654281) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00372, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01215, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01592, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02095, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02333, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02749, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03009, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03202, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03448, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-12893) 2097152, #[(⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00388, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00931, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01508, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01592, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02333, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02463, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02884, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03009, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03448, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (786079) 33554432, #[(⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00378, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01129, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01508, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02095, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02333, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02588, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02884, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03202, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03448, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-34961) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00371, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01996, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02463, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02588, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02884, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02749, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03009, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03202, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03448, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-420755) 33554432, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00395, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00938, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01517, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01597, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02342, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02473, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02898, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03018, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03460, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-873411) 33554432, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00388, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01216, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01597, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02104, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02342, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02750, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03018, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03214, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03460, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1377197) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00391, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01133, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01517, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02104, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02342, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02597, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02898, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03214, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03460, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (14401) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00387, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02003, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02473, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02597, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v02898, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02750, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03018, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (EN.Certificate.SharedKeys.v03214, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03460, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-303035) 67108864, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01215, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04016, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04296, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05289, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05929, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06129, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06541, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08738, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08993, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05608, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06542, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08410, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08994, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09705, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10274, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10675, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10908, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (505993) 33554432, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01216, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04015, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04296, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05288, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05929, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05607, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06541, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08409, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08993, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06130, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06542, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08739, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08994, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09703, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10274, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10674, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10908, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-61505) 16777216, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01214, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04912, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v05288, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05289, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05929, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08249, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08409, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08738, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08993, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08252, ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩), (EN.Certificate.SharedKeys.v08739, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08410, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08994, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10390, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10674, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10675, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10908, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2379383) 67108864, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01212, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05142, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06130, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05608, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06542, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08252, ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩), (EN.Certificate.SharedKeys.v08739, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08410, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08994, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09585, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09703, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09705, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10274, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10390, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10674, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10675, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10908, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-201933) 33554432, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01213, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05140, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05607, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06129, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06541, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08249, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08409, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08738, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08993, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09585, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09703, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09705, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10274, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10390, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10674, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10675, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10908, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-59679) 16777216, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00938, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03851, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04147, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04172, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04661, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04876, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05728, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05777, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06906, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04876, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05728, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05777, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06906, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07352, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07945, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07978, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08193, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-504211) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00931, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04015, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04172, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04581, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04661, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05607, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05777, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06706, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06906, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05607, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05777, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06706, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06906, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07778, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07978, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08103, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08193, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1473793) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00934, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03989, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04147, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04581, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04661, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05527, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05728, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06706, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06906, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05527, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05728, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06706, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06906, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07745, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07945, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08103, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08193, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (8475) 4194304, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00930, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v04812, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04876, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v05527, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05728, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05607, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05777, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v06706, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06906, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07242, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07352, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07745, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07945, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07778, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07978, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08103, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08193, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (8475) 4194304, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-725113) 67108864, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04016, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15982, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16054, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16314, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16494, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16363, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16598, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17708, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16760, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16996, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18175, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18580, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18267, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18695, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19688, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16760, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16996, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18175, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18580, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18267, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18695, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19168, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19688, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19415, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19485, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20083, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20403, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20186, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20454, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20541, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20647, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-97305) 67108864, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04015, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16027, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16054, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16446, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16494, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16536, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16598, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17797, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16926, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16996, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18480, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18580, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18654, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18695, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19622, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19688, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16926, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16996, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18480, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18580, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18654, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18695, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19622, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19688, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19002, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19485, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20374, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20403, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20427, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20454, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20589, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20647, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (567905) 67108864, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04014, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16233, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16314, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16446, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16494, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17682, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17708, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17797, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18094, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18175, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18480, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18580, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19113, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19622, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19688, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18094, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18175, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18480, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18580, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19113, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19168, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19622, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19688, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20044, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20083, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20374, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20403, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20493, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20541, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20589, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20647, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (82703) 33554432, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04013, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16292, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16363, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16536, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16598, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17682, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17708, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17797, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17835, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18234, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18267, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18654, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18695, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19113, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19622, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19688, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18234, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18267, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18654, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18695, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19113, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19168, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19622, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19688, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20147, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20186, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20427, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20454, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20493, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20541, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20589, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20647, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1199) 8388608, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04012, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16709, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16760, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16926, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16996, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18094, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18175, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18480, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18580, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18234, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18267, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18654, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18695, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19113, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19168, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19622, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19688, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18947, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19415, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19002, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19485, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20044, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20083, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20374, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20403, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20147, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20186, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20427, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20454, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20493, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20541, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20589, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20647, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (1199) 8388608, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (725115) 16777216, #[(⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00431, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01237, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v01650, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02174, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02381, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02689, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02993, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03251, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03497, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (789341) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00440, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00978, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01645, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01650, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02381, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02482, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02981, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02993, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03497, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (6305057) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00434, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01226, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01645, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02174, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02381, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02677, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02981, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03251, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03497, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (503377) 8388608, #[(⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00430, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01890, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02482, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02677, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02981, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02689, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02993, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03251, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03497, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-284055) 16777216, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01237, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04022, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04307, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05296, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05940, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05601, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06535, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08417, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09001, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06154, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06576, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08780, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09019, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09698, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10269, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10682, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10915, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-733249) 33554432, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01236, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04041, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04307, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05351, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05940, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06124, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06535, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08746, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09001, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05635, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06576, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08429, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09019, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09690, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10269, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10695, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10915, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3693815) 67108864, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01235, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04925, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v05296, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05351, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05940, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08266, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08417, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08746, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09001, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08282, ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩), (EN.Certificate.SharedKeys.v08780, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08429, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09019, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10397, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10682, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10695, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10915, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-120367) 33554432, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01234, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05128, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05601, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06124, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06535, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08266, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08417, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08746, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09001, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09558, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v09698, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09690, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10269, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10397, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10682, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10695, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10915, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-508257) 67108864, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01233, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05168, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06154, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05635, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06576, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08282, ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩), (EN.Certificate.SharedKeys.v08780, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08429, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09019, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09558, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v09698, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09690, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10269, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10397, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10682, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10695, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10915, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1099347) 33554432, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04022, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15983, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16056, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16315, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16496, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16362, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16597, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17709, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17836, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16761, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16997, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18176, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18581, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18266, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18694, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16761, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16997, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18176, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18581, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18266, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18694, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19169, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19420, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19490, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20084, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20404, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20185, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20453, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20542, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20648, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (158975) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04021, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16028, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16056, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16448, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16496, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16535, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16597, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17798, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17836, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16927, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16997, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18481, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18581, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18653, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18694, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16927, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16997, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18481, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18581, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18653, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18694, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19623, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19006, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19490, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20375, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20404, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20426, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20453, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20648, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1402609) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04020, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16235, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16315, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16448, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16496, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17684, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17709, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17798, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17836, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18095, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18176, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18481, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18581, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19114, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18095, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18176, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18481, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18581, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19114, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19169, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19623, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20045, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20084, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20375, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20404, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20494, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20542, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20648, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (858815) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04019, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16290, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16362, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16535, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16597, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17684, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17709, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17798, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17836, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18233, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18266, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18653, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18694, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19114, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18233, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18266, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18653, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18694, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19114, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19169, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19623, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20146, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20185, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20426, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20453, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20494, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20542, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20648, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (2815049) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04018, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16710, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16761, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16927, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16997, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18095, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18176, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18481, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18581, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18233, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18266, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18653, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18694, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19114, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18951, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19420, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19006, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19490, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20045, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20084, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20375, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20404, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20146, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20185, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20426, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20453, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20494, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20542, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20648, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (2815049) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04018, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16710, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16761, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16927, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16997, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18095, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18176, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18481, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18581, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18233, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18266, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18653, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18694, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19114, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19169, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19623, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19689, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18951, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19420, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19006, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19490, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20045, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20084, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20375, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20404, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20146, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20185, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20426, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20453, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20494, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20542, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20590, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20648, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-209603) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00420, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v00955, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01633, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v01634, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02370, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02433, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02940, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02943, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03477, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (57507) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00416, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01257, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v01634, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v02163, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02370, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02639, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02943, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03231, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03477, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (14473) 33554432, #[(⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00417, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01256, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01633, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02163, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02370, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v02636, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02940, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03231, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03477, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-517595) 33554432, #[(⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00415, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01841, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02433, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02636, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02940, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v02639, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v02943, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (EN.Certificate.SharedKeys.v03231, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v03477, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-126815) 8388608, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01258, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04029, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04313, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05345, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05953, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05622, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06556, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08423, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09007, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06167, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06618, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08871, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09080, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09672, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10253, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10689, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10922, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1550407) 67108864, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01257, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04066, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v04313, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05393, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05953, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06142, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06556, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08767, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09007, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05649, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06618, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08470, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09080, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09711, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10253, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10723, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10922, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-685763) 33554432, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01256, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04930, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05345, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05393, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (EN.Certificate.SharedKeys.v05953, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08278, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08423, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08767, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09007, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08318, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08871, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08470, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09080, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10404, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10689, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10723, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10922, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (261701) 8388608, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01255, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05149, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05622, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06142, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06556, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v08278, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08423, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08767, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09007, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09540, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09672, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09711, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10253, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10404, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10689, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10723, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10922, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (276255) 16777216, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01254, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05175, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v06167, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05649, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v06618, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v08318, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08871, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v08470, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09080, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09540, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09672, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09711, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v10253, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10404, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10689, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10723, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10922, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-936341) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00955, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03857, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04183, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04184, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04672, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04855, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05742, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05745, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06913, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04888, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05782, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05783, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06944, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07359, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07984, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07985, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08200, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-512899) 33554432, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00950, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04028, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04184, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04600, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04672, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05544, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05745, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06713, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06913, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05621, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05783, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06744, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06944, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07785, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07985, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08110, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08200, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (908263) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00951, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04027, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04183, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04600, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v04672, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05541, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05742, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v06713, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06913, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05618, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05782, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v06744, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06944, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07784, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07984, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08110, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08200, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (263781) 16777216, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00949, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04754, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v04855, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05541, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05742, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05544, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v05745, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩), (EN.Certificate.SharedKeys.v06713, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v06913, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07249, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07359, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07784, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07984, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07785, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07985, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08110, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08200, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (139893) 8388608, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00948, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04819, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩), (EN.Certificate.SharedKeys.v04888, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v05618, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05782, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v05621, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (EN.Certificate.SharedKeys.v05783, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (EN.Certificate.SharedKeys.v06744, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v06944, ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v07249, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07359, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07784, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07984, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07785, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v07985, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v08110, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v08200, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2231639) 67108864, #[(⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04029, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15984, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16057, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16322, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16498, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16600, ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17710, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17837, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16751, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16986, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18179, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18584, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18261, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18688, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19170, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19690, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16763, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16999, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18185, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18591, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18268, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18696, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19177, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19698, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19426, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19496, ⟨#[1, 0, 5, 6, 3, 4, 2], #[1, 0, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20085, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20405, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20187, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20455, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20543, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20649, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02352
end
