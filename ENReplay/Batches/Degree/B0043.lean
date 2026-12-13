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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P010
public import ENReplay.Keys.P017

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1731013) 67108864, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04195, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16324, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16392, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16602, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16663, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17712, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17728, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17884, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17911, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18318, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18361, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18759, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18812, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19279, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19321, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19825, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19876, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18329, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18366, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18772, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18818, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19283, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19325, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19830, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19881, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20301, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20349, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20580, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20638, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20709, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20746, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20776, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20803, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (618255) 33554432, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04194, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16326, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16393, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16604, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16664, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17712, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17728, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17884, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17911, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18319, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18362, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18760, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18813, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19279, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19321, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19825, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19876, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18330, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18367, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18773, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18819, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19283, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19325, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19830, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19881, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20302, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20350, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20581, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20639, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20709, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20746, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20776, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20803, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (722943) 33554432, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2875, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04193, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16800, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16844, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17146, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17216, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18318, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18361, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18759, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18812, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18319, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18362, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18760, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18813, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19279, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19321, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19825, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19876, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19912, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19934, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19962, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19990, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20301, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20349, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20580, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20638, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20302, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20350, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20581, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20639, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20709, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20746, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20776, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20803, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1607) 8388608, #[(⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04192, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16809, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v16853, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17157, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17227, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18329, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18366, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18772, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18818, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18330, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18367, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18773, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18819, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19283, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19325, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19830, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19881, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19912, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19934, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19962, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19990, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20301, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20349, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20580, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20638, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20302, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20350, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20581, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20639, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20709, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20746, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20776, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20803, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-955703) 33554432, #[(⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 3, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00594, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01677, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01785, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03033, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03349, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03075, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03474, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03615, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03711, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-325723) 16777216, #[(⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00604, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01534, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01785, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02794, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03349, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02933, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03474, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03522, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03711, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1498929) 67108864, #[(⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00593, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02037, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02794, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03033, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03349, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03094, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03522, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03615, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03711, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-910081) 8388608, #[(⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00592, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v02248, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02933, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03075, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03474, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03094, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03522, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03615, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03711, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-290615) 33554432, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01677, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04203, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04441, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05801, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06972, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06998, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08527, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09474, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07390, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08047, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10184, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10897, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10210, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10923, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11474, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11755, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-470143) 33554432, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01676, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04277, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04441, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06591, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06972, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06640, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06998, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09324, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09474, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07683, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08047, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10662, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10897, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10690, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10923, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11600, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11755, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (93693) 33554432, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01675, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05373, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05801, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06591, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06972, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08444, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08527, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09324, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09474, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09987, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10184, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10662, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10897, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11249, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11474, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11600, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11755, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1153) 2097152, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01674, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05408, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05815, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06640, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06998, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08444, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08527, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v09324, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09474, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10015, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10210, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10690, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10923, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11249, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11474, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11600, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11755, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-717405) 33554432, #[(⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01673, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07195, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07390, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07683, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08047, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09987, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10184, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10662, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10897, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10015, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10210, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10690, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10923, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11249, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11474, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11600, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11755, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (739) 262144, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04203, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16013, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16087, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16394, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16666, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16670, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17729, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17914, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16855, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17232, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18368, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18823, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18372, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18827, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19333, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19893, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16855, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17232, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18368, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18823, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18372, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18827, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19333, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19893, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19937, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19995, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20359, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20653, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20361, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20655, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20755, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20804, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1053883) 67108864, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04202, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16061, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16087, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16606, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16666, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16613, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16670, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17889, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17914, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17162, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17232, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18781, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18823, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18785, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18827, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19842, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19893, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17162, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17232, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18781, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18823, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18785, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18827, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19842, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19893, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19974, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19995, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20595, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20653, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20597, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20655, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20777, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20804, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-31307) 67108864, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04201, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16327, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16394, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16606, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16666, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17714, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17729, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17889, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17914, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18333, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18368, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18781, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18823, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19291, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19333, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19842, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19893, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18333, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18368, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18781, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18823, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19291, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19333, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19842, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19893, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20311, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20359, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20595, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20653, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20718, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20755, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20777, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20804, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-345825) 33554432, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04200, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16332, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16396, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16613, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16670, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17714, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17729, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17889, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17914, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18337, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18372, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18785, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18827, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19291, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19333, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19842, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19893, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18337, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18372, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18785, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18827, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19291, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19333, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19842, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19893, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20313, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20361, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20597, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20655, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20718, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20755, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20777, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20804, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (350761) 67108864, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04199, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16811, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16855, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17162, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17232, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18333, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18368, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18781, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18823, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18337, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18372, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18785, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18827, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19291, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19333, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19842, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19893, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19920, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19937, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19974, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19995, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20311, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20359, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20595, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20653, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20313, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20361, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20597, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20655, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20718, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20755, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20777, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20804, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (350761) 67108864, #[(⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-4225951) 67108864, #[(⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 3, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00622, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01693, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01801, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v03054, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03386, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03054, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03386, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03631, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03724, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-275115) 16777216, #[(⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00629, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01551, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01801, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02828, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03386, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02828, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03386, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03538, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03724, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-658463) 67108864, #[(⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00621, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v02116, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02828, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03054, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03386, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v03152, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03538, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (EN.Certificate.SharedKeys.v03631, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v03724, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-658463) 67108864, #[(⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 5, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-494837) 16777216, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01693, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04208, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04447, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05808, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06985, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05808, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06985, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08533, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09480, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07395, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08053, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10191, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10904, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10191, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10904, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11760, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-86857) 67108864, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01692, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04283, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04447, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06605, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06985, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06605, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06985, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09330, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09480, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07689, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08053, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10669, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10904, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10669, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10904, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11605, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11760, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-422857) 67108864, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01691, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05387, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05808, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06605, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06985, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v08457, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (EN.Certificate.SharedKeys.v08533, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09330, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09480, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09994, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10191, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10669, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10904, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v11255, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11605, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11760, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-422857) 67108864, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1285075) 67108864, #[(⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01690, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07201, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07395, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07689, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v08053, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09994, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10191, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10669, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10904, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v09994, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10191, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10669, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10904, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v11255, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11480, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11605, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11760, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1495015) 67108864, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6591, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7743, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04208, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16014, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16088, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16395, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16668, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16395, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16668, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17730, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17915, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16856, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17233, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18369, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18369, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19334, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19894, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16856, ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17233, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18369, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18369, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19334, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19894, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19938, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19996, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20360, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20360, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20756, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20805, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-260615) 33554432, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 511, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04207, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16062, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16088, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16608, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16668, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16608, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16668, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17890, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17915, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17163, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17233, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18782, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18782, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19843, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19894, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17163, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17233, ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v18782, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18782, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19843, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19894, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19975, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19996, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20596, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20596, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20778, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20805, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (57263) 33554432, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04206, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16329, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16395, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16608, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16668, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17716, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v17730, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17890, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17915, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18334, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18369, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18782, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19292, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19334, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19843, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19894, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18334, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18369, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18782, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19292, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19334, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19843, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19894, ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20312, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20360, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20596, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20719, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20756, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20778, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20805, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (57263) 33554432, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2423, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6591, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-123079) 67108864, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04205, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v16812, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v16856, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17163, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17233, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v18334, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18369, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18782, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v18334, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18369, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18782, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v18824, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19292, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19334, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19843, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19894, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19921, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19938, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19975, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v19996, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20312, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20360, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20596, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20312, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20360, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20596, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20654, ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v20719, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20756, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20778, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20805, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-123079) 67108864, #[(⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2875, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7103, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7743, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8190, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8191, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (833895) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 62, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00478, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01291, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02561, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02638, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03096, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01708, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03108, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03232, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03607, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (32973) 2097152, #[(⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00476, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01428, ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02632, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v02781, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v03222, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v01708, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v03108, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03232, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03607, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1806567) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00487, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01280, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01699, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02561, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03096, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02632, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03222, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03108, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03607, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-578915) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00483, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01417, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01699, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02638, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03096, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02781, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (EN.Certificate.SharedKeys.v03222, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (EN.Certificate.SharedKeys.v03232, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩), (EN.Certificate.SharedKeys.v03607, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1350227) 8388608, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01423, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04215, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04364, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06338, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06771, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06387, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06797, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09159, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09349, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07600, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07846, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10378, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10709, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10404, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10723, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11247, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11472, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (459991) 16777216, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01428, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04120, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04364, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05648, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06771, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05683, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06797, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08467, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09349, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07279, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07846, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10034, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10709, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10048, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10723, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11069, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11472, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1302535) 33554432, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01422, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05015, ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05648, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06338, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06771, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07440, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08467, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09159, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09349, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09760, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10034, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10378, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10709, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10957, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11069, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11247, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11472, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2451689) 33554432, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01421, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05064, ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05683, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06387, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06797, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07440, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08467, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09159, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09349, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09793, ⟨#[3, 5, 1, 0, 2, 4], #[3, 2, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v10048, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10404, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10723, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10957, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11069, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11247, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11472, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1629909) 33554432, #[(⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01420, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07076, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07279, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07600, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07846, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09760, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10034, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10378, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10709, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09793, ⟨#[3, 5, 1, 0, 2, 4], #[3, 2, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v10048, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10404, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10723, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10957, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11069, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11247, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11472, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1473259) 67108864, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01291, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04072, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04322, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05494, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06660, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05543, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06714, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08339, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09221, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07250, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07786, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09859, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10478, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09908, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10534, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10999, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11425, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-97427) 33554432, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01286, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04214, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v04322, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06212, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06660, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06261, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06714, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09092, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09221, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07599, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07786, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10279, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10478, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10311, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10534, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11200, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11425, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (3553717) 67108864, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01285, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04992, ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05494, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06212, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06660, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07408, ⟨#[2, 5, 0, 1, 3, 4], #[2, 3, 0, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v08339, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09092, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09221, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09745, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v09859, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10279, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10478, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10930, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v10999, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11200, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11425, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-224837) 33554432, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01284, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v05016, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v05543, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06261, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06714, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v07408, ⟨#[2, 5, 0, 1, 3, 4], #[2, 3, 0, 4, 5, 1]⟩), (EN.Certificate.SharedKeys.v08339, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09092, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09221, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09762, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09908, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10311, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10534, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10930, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v10999, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11200, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11425, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (84081) 67108864, #[(⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01283, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07042, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07250, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07599, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v07786, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09745, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v09859, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10279, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10478, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09762, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v09908, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10311, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10534, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10930, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v10999, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11200, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11425, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1293813) 33554432, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04215, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16032, ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩), (EN.Certificate.SharedKeys.v16089, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16933, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17236, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16948, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v17245, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18865, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19342, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17117, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17328, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19107, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19615, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19115, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19624, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20830, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20961, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17292, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17348, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19535, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19645, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19544, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19654, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20945, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20991, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20148, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20428, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21106, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21155, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21115, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21216, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21250, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2992595) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04214, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16042, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩), (EN.Certificate.SharedKeys.v16089, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩), (EN.Certificate.SharedKeys.v16959, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17236, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16963, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17245, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18877, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19342, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17277, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17328, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19615, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19514, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19624, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20931, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20961, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17131, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17348, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19128, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19645, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19137, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19654, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20853, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20991, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20159, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20428, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21127, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21155, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21250, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-8136031) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04213, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16859, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16933, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16959, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v17236, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18829, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18865, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18877, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19342, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19017, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19107, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19615, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v20806, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20830, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20931, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20961, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19038, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19535, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19128, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19645, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v20815, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20945, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20853, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20991, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21090, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21106, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21127, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21155, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21179, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21216, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21250, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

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
  replayPatternAt 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (4387379) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04212, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v16866, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16948, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v16963, ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v17245, ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v18829, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18865, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v18877, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v19342, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19025, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19115, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19514, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19624, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20806, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20830, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20931, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20961, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v19047, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19544, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19137, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19654, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20815, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20945, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20853, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20991, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21095, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21115, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21179, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21216, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21250, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (2522513) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2936, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04211, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17014, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17117, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17277, ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v17328, ⟨#[0, 1, 4, 5, 3, 6, 2], #[0, 1, 6, 4, 2, 3, 5]⟩), (EN.Certificate.SharedKeys.v19017, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19107, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19505, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19615, ⟨#[0, 1, 3, 5, 4, 6, 2], #[0, 1, 6, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v19025, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19115, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19514, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v19624, ⟨#[0, 1, 5, 3, 4, 6, 2], #[0, 1, 6, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v20806, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20830, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20931, ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20961, ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v20109, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20148, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20159, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20428, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21090, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21106, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21127, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21155, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21095, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21115, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21179, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21216, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21250, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (2748395) 67108864, #[(⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2936, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15277, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15807, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v04210, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v17028, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17292, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17131, ⟨#[1, 0, 4, 5, 6, 2, 3], #[1, 0, 5, 6, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v17348, ⟨#[1, 0, 4, 5, 6, 3, 2], #[1, 0, 6, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v19038, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19535, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19128, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19645, ⟨#[1, 0, 3, 5, 6, 4, 2], #[1, 0, 6, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v19047, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19544, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19137, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v19654, ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v20815, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20945, ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20853, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20991, ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v20109, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20148, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v20159, ⟨#[1, 0, 5, 6, 4, 3, 2], #[1, 0, 6, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v20428, ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v21090, ⟨#[0, 1, 3, 6, 4, 5, 2], #[0, 1, 6, 2, 4, 5, 3]⟩), (EN.Certificate.SharedKeys.v21106, ⟨#[0, 2, 3, 5, 4, 6, 1], #[0, 6, 1, 2, 4, 3, 5]⟩), (EN.Certificate.SharedKeys.v21127, ⟨#[2, 0, 3, 5, 6, 4, 1], #[1, 6, 0, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v21155, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21095, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21115, ⟨#[0, 2, 5, 3, 4, 6, 1], #[0, 6, 1, 3, 4, 2, 5]⟩), (EN.Certificate.SharedKeys.v21129, ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v21161, ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩), (EN.Certificate.SharedKeys.v21179, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21216, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v21225, ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v21250, ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1715559) 33554432, #[(⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00511, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01307, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01724, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02583, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v03145, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02583, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (EN.Certificate.SharedKeys.v03145, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03154, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03625, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (73601) 2097152, #[(⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00508, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (EN.Certificate.SharedKeys.v01444, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v01724, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v02708, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03145, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v02708, ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩), (EN.Certificate.SharedKeys.v03145, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v03238, ⟨#[4, 3, 0, 1, 2], #[2, 3, 4, 1, 0]⟩), (EN.Certificate.SharedKeys.v03625, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1672815) 67108864, #[(⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v00507, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (EN.Certificate.SharedKeys.v01338, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (EN.Certificate.SharedKeys.v02583, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (EN.Certificate.SharedKeys.v02708, ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩), (EN.Certificate.SharedKeys.v03145, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v01731, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03154, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩), (EN.Certificate.SharedKeys.v03238, ⟨#[4, 3, 0, 1, 2], #[2, 3, 4, 1, 0]⟩), (EN.Certificate.SharedKeys.v03625, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1672815) 67108864, #[(⟨4, 30, 1, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-4817149) 33554432, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01440, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04221, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04370, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06352, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06784, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06352, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v06784, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v09165, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09355, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07606, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07852, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10385, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10385, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10716, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11253, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11478, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-46457) 4194304, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01444, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04125, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04370, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05662, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06784, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05662, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06784, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08474, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09355, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07284, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07852, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v10041, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10041, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10716, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11074, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11478, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (2687147) 67108864, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01439, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v05040, ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩), (EN.Certificate.SharedKeys.v05662, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06352, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v06784, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v07453, ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩), (EN.Certificate.SharedKeys.v08474, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09165, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09355, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09787, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10041, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10385, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10963, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11074, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11253, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11478, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (2687147) 67108864, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2276225) 67108864, #[(⟨5, 62, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 922, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01438, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07082, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07284, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07606, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07852, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09787, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10041, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10385, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (EN.Certificate.SharedKeys.v10716, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09787, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (EN.Certificate.SharedKeys.v10041, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10385, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (EN.Certificate.SharedKeys.v10716, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10963, ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩), (EN.Certificate.SharedKeys.v11074, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11253, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11478, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-232885) 67108864, #[(⟨5, 62, 1, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(EN.Certificate.SharedKeys.v01307, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v04077, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (EN.Certificate.SharedKeys.v04328, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v05501, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (EN.Certificate.SharedKeys.v06673, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (EN.Certificate.SharedKeys.v05501, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (EN.Certificate.SharedKeys.v06673, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (EN.Certificate.SharedKeys.v08346, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩), (EN.Certificate.SharedKeys.v09227, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v07255, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (EN.Certificate.SharedKeys.v07792, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (EN.Certificate.SharedKeys.v09866, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v10485, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v09866, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v10485, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (EN.Certificate.SharedKeys.v11005, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (EN.Certificate.SharedKeys.v11431, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows02800
end
