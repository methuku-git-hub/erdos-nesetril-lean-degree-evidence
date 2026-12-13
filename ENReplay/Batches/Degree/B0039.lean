module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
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
public import ENReplay.Keys.P004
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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-799428602435510126895125864253861827) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6583, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04078, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15992, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16348, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16618, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16348, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16618, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17699, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17874, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16822, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18308, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18308, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19233, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19769, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16822, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18308, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18308, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19233, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19769, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19910, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19959, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20245, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20512, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20245, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20512, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20676, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20748, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (622159) 33554432, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04077, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16033, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16066, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16551, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16618, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16551, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16618, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17852, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17874, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17118, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19727, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19769, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17118, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19727, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19769, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19941, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19959, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20464, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20512, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20464, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20512, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20711, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20748, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-35307891404106556524440558514157475) 1154697861145493248905740962964176896, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04076, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16261, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16348, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16551, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16618, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17668, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17699, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17852, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17874, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18278, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18308, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19199, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19233, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19727, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19769, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18278, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18308, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19199, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19233, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19727, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19769, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20245, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20464, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20512, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20657, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20676, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20711, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20748, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-513007) 16777216, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (5698696860199510223446241219997821) 494870511919497106673888984127504384, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04075, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16779, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16822, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17118, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17180, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18278, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18308, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18278, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18308, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18747, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19199, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19233, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19727, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19769, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19896, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19910, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19941, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19959, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20245, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20464, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20512, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20206, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20245, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20464, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20512, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20657, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20676, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20711, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20748, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (386397) 33554432, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1324795) 67108864, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01329, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04085, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04335, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05517, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06681, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05559, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06721, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08363, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09236, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07232, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07761, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09875, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10494, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09917, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10543, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11014, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-6697847) 67108864, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01328, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04228, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04335, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06227, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06681, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06269, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06721, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09104, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09236, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07576, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07761, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10287, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10494, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10318, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10543, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11214, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2873793) 67108864, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01327, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05007, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05517, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06227, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06681, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07435, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08363, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09104, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09236, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09753, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09875, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10287, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10494, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10945, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11014, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11214, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-990851) 33554432, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01326, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05025, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05559, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06269, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06721, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07435, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08363, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09104, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09236, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09769, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09917, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10318, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10543, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10945, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11014, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11214, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-13856399) 67108864, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01325, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07023, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07232, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07576, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07761, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09753, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09875, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10287, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10494, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09769, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09917, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10318, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10543, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10945, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11014, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11214, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11439, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-515581) 4194304, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04085, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15993, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16350, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16619, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16356, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16625, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17701, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17875, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16817, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17174, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18309, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18748, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18316, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18756, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19234, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16823, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18310, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18749, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18317, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18757, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19235, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19911, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19960, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20246, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20252, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20520, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20677, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20749, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1279470691038922411996194911755829083) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04084, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16034, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16067, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16552, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16619, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16625, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17853, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17875, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17112, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17174, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18748, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18716, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18756, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19728, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17119, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18711, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18749, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18757, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19729, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19942, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19960, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20465, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20472, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20520, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20712, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20749, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2214917) 33554432, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04083, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16262, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16350, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16552, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16619, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17669, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17701, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17853, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17875, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18278, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18309, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18748, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19200, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19234, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19728, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18279, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18310, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18711, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18749, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19201, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19235, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19729, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20246, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20465, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20658, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20677, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20712, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20749, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3683811) 67108864, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04082, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16267, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16356, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16558, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16625, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17669, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17701, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17853, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17875, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18283, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18316, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18716, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18756, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19200, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19234, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19728, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18284, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18317, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18757, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19201, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19235, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19729, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20213, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20252, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20472, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20520, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20658, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20677, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20712, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20749, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-501839688827462412001212309565095203) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04081, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16774, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16817, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17112, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17174, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18278, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18309, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18710, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18748, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18283, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18316, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18716, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18756, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19200, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19234, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19728, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19770, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19897, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19911, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19942, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19960, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20246, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20465, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20213, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20252, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20472, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20520, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20658, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20677, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20712, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20749, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (539151) 8388608, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04080, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16780, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16823, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17119, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17181, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18279, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18310, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18711, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18749, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18284, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18317, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18757, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19201, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19235, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19729, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19771, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19897, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19911, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19942, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19960, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20246, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20465, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20513, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20213, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20252, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20472, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20520, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20658, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20677, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20712, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20749, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-740857) 67108864, #[(⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 0, 3]⟩, -1), (⟨5, 62, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00492, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01350, ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02579, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02716, ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩), (EN.Certificate.SharedKeys.v03135, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01736, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03161, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03244, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03618, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-439863) 33554432, #[(⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00494, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01344, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02570, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02705, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03128, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01736, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03161, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03244, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03618, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (214171) 33554432, #[(⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00504, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01298, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01715, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02570, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03128, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02579, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03135, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03161, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03618, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1674051) 33554432, #[(⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00497, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01435, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01715, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02705, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03128, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02716, ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩), (EN.Certificate.SharedKeys.v03135, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03244, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03618, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-719853) 33554432, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01350, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04091, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04341, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05524, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06688, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05580, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06734, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08377, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09264, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07262, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07807, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09896, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10522, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09945, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10578, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11039, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11446, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-558775) 8388608, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01349, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04233, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04341, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06234, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06688, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06290, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06734, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09117, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09264, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07611, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07807, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10299, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10522, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10353, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10578, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11221, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11446, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (7147) 33554432, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01348, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04999, ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05524, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06234, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06688, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07417, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08377, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09117, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09264, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09750, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09896, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10299, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10522, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10942, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11039, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11221, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11446, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2384097) 67108864, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01347, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05043, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05580, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06290, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06734, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07417, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08377, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09117, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09264, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09791, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09945, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10353, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10578, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10942, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11039, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11221, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11446, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2393287) 16777216, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01346, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07056, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07262, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07611, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07807, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09750, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09896, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10299, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10522, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09791, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09945, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10353, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10578, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10942, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11039, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11221, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11446, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-248093223292716351966524139189719497) 6928187166872959493434445777785061376, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04091, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15994, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16068, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16351, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16620, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16359, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16627, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17703, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17879, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16824, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17183, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18313, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18753, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18321, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18762, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19239, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19776, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16824, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17183, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18313, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18753, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18321, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18762, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19239, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19776, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19913, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19963, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20249, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20517, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20256, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20525, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20681, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20750, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (213038404224986638999799045609844013) 6928187166872959493434445777785061376, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04090, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16035, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16068, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16553, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16620, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16561, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16627, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17855, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17879, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17121, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17183, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18713, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18753, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18722, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18762, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19734, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19776, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17121, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17183, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18713, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18753, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18722, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18762, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19734, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19776, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19945, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19963, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20469, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20517, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20477, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20525, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20713, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20750, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1336098505327440363658655048346080975) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04089, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16263, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16351, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16553, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16620, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17670, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17703, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17855, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17879, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18280, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18313, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18713, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18753, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19239, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19734, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19776, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18280, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18313, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18713, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18753, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19205, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19239, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19734, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19776, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20210, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20249, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20469, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20517, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20662, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20681, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20713, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20750, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (585747) 67108864, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04088, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16270, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16359, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16561, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16627, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17670, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17703, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17855, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17879, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18288, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18321, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18722, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18762, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19239, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19734, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19776, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18288, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18321, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18722, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18762, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19205, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19239, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19734, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19776, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20217, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20256, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20477, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20525, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20662, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20681, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20713, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20750, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (973524830441891945557758095306739001) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04087, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16781, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16824, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17121, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17183, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18280, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18313, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18713, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18753, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18288, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18321, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18722, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18762, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19205, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19239, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19734, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19776, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19899, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19913, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19945, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19963, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20210, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20249, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20469, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20517, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20217, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20256, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20477, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20525, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20662, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20681, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20713, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20750, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (4714955) 67108864, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (449061) 8388608, #[(⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 0, 3]⟩, -1), (⟨5, 62, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00516, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01371, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (EN.Certificate.SharedKeys.v02673, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02618, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v03185, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v01749, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03190, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03196, ⟨#[4, 2, 1, 0, 3], #[3, 2, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03634, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (59133) 4194304, #[(⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00518, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01365, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02612, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02667, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (EN.Certificate.SharedKeys.v03178, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01749, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03190, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03196, ⟨#[4, 2, 1, 0, 3], #[3, 2, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03634, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (6719873) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00520, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01360, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v01743, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02667, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (EN.Certificate.SharedKeys.v03178, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02618, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v03185, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03196, ⟨#[4, 2, 1, 0, 3], #[3, 2, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03634, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (2756389) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 2, 0]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00523, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩), (EN.Certificate.SharedKeys.v01356, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01743, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02612, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03178, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02673, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03185, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03190, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03634, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3117215) 67108864, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01371, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04097, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04348, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05538, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06702, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05566, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06728, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08391, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09271, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07268, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07814, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09903, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10529, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09938, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10571, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11046, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11453, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-6650027) 67108864, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01370, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04237, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v04348, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06248, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06702, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06276, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06728, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09124, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09271, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07615, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v07814, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10306, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10529, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10346, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10571, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11228, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11453, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-805123) 67108864, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01369, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05011, ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05538, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06248, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06702, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07429, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08391, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09124, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09271, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09757, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v09903, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10306, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10529, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10952, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11046, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11228, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11453, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-7173313) 67108864, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01368, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05029, ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05566, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06276, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06728, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07429, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08391, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09124, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09271, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09784, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09938, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10346, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10571, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10952, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11046, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11228, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11453, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-9411751) 33554432, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01367, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07063, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07268, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07615, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (EN.Certificate.SharedKeys.v07814, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09757, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v09903, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10306, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10529, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09784, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v09938, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10346, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10571, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10952, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11046, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11228, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11453, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1401285918283083279584901319067) 10141204801825835211973625643008, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04097, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15995, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16069, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16353, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16622, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16357, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16626, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17705, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17880, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16825, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17184, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18314, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18754, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18320, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18761, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19240, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19777, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16825, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17184, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18314, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18754, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18320, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18761, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19240, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19777, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19914, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19964, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20250, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20518, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20255, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20524, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20682, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20751, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (14087704943387243701646658595) 5070602400912917605986812821504, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04096, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16036, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16069, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16555, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16622, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16559, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16626, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17856, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17880, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17122, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17184, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18714, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18754, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18721, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18761, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19735, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19777, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17122, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17184, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18714, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18754, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18721, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18761, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19735, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19777, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19946, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19964, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20470, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20518, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20476, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20524, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20714, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20751, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-6247337391244393716114782762689) 141976867225561692967630759002112, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04095, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16265, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16353, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16555, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16622, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17671, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17705, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17856, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17880, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18281, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18314, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18714, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18754, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19240, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19735, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19777, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18281, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18314, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18714, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18754, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19206, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19240, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19735, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19777, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20250, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20470, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20518, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20663, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20682, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20714, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20751, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (473557) 16777216, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04094, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16268, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16357, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16559, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16626, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17671, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17705, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17856, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17880, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18287, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18320, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18721, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18761, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19240, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19735, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19777, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18287, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18320, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18721, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18761, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19206, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19240, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19735, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19777, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20216, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20255, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20476, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20524, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20663, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20682, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20714, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20751, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (8347653) 67108864, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04093, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16782, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16825, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17122, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17184, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18281, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18314, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18714, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18754, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18287, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18320, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18721, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18761, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19206, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19240, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19735, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19777, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19900, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19914, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19946, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19964, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20211, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20250, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20470, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20518, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20216, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20255, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20476, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20524, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20663, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20682, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20714, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20751, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (8347653) 67108864, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (886365) 67108864, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01387, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04103, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04353, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05622, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06746, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05622, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06746, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08423, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09277, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07220, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07754, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09952, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10585, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09952, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10585, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11052, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11459, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-6855331) 67108864, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01386, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04250, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04353, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06304, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06746, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06304, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06746, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09129, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09277, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07569, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07754, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10313, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10585, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10313, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10585, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11234, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11459, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-110277) 67108864, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01385, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05050, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05622, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06304, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06746, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07472, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08423, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09129, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09277, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09764, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09952, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10313, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10585, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10961, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11052, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11234, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11459, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-110277) 67108864, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2581357) 16777216, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01384, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07016, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07220, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07569, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07754, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09764, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09952, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10313, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10585, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09764, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v09952, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10313, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10585, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10961, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11052, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11234, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11459, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-119165) 8388608, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04103, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15996, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17710, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17881, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16815, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18322, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18763, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18322, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18763, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19241, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19778, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16827, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18328, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18770, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18328, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18770, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19246, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19784, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19915, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19965, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20683, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20752, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-631) 65536, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04102, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16038, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16070, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16563, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16563, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17857, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17881, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17111, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18763, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18763, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19736, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19778, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17124, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18723, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18770, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18723, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18770, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19784, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19940, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19965, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20715, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20752, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1574531) 33554432, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04101, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16271, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16365, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16563, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16629, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17672, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17710, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17857, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17881, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18282, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18322, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18763, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19241, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19736, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19778, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18289, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18328, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18723, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18770, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19212, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19246, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19784, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20218, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20664, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20683, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20715, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20752, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1574531) 33554432, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1262456682616719137945440273047179729) 24288266630011289939358529204009304064, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04100, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16773, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16815, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17111, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17173, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18282, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18322, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18763, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18282, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18322, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18715, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18763, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19207, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19241, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19736, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19778, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19895, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19915, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19940, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19965, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20218, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20218, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20664, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20683, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20715, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20752, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2601747) 67108864, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04099, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16784, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16827, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17124, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17186, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18289, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18328, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18723, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18770, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18289, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18328, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18723, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18770, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19212, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19246, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19742, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19784, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19895, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19915, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19940, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19965, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20218, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20218, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20257, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20478, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20526, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20664, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20683, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20715, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20752, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5443713) 67108864, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04108, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v15997, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16071, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16366, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16630, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16366, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16630, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17711, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17882, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16818, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17175, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18323, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18323, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19242, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19779, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16818, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17175, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18323, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18323, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19242, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19779, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19916, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19966, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20258, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20258, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20684, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20753, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-374367861610513466066210656315501187) 6928187166872959493434445777785061376, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04107, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16039, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16071, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16564, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16630, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16564, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16630, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17858, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17882, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17113, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17175, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19737, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19779, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17113, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17175, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v19737, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19779, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19941, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19966, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20479, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20479, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20716, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20753, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-343955) 8388608, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04106, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16272, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16366, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16564, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16630, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17673, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17711, ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v17858, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17882, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18284, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18323, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19208, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19242, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19737, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19779, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18284, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18323, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19208, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19242, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19737, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19779, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20219, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20258, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20479, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20665, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20684, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20716, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20753, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-343955) 8388608, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (580529947144434440013784718371504685) 13856374333745918986868891555570122752, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04105, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16775, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16818, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17113, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17175, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18284, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18323, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18284, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18323, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18717, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18764, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v19208, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19242, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19737, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19779, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19896, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19916, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19941, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19966, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20219, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20258, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20479, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20219, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20258, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20479, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20527, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20665, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20684, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20716, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20753, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (1405803) 33554432, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02544
end
